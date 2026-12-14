"""Exact control of unique-oracle calls in the counter's window chain.

Enumerates every tie subset at every reachable state. Maximizes the total
number of unique-oracle calls; among maximizers, minimizes major cycles.
Checks the two-step descent identity used in the burst theorem, and replays
each optimizing trajectory through the exact rational Wolfe box engine.
No asymptotic growth is inferred from the computed optima.
"""
import argparse
from functools import lru_cache
import json
from pathlib import Path


def gamma(rows):
    g = []
    for j, row in enumerate(rows):
        assert row.bit_length() == j + 1
        g.append(1 - sum(g[i] for i in range(j) if row >> i & 1))
    return tuple(g)


def masks(g):
    zeros = sum(1 << j for j, x in enumerate(g) if x == 0)
    negative = sum(1 << j for j, x in enumerate(g) if x < 0)
    return zeros, negative


def transition(rows, entering):
    if not entering:
        return (1,) + tuple((r << 1) | 1 for r in rows)
    nu = entering.bit_length() - 1
    return rows[:nu] + (entering,) + rows[nu + 1:]


def geometric_replay(k, trace, c):
    from random_ties import Instance, affine_minimum, combine, wolfe
    inst = Instance(k, c)

    def corral(rows):
        p = k - len(rows)
        prefix = frozenset(range(p))
        return frozenset([frozenset()] + [
            prefix | frozenset(p + i for i in range(len(rows)) if row >> i & 1)
            for row in rows])

    choices = {}
    expected_corrals = []
    for step in trace:
        rows, entering = tuple(step['rows']), step['entering']
        z, _ = masks(gamma(rows))
        p = k - len(rows)
        choices[corral(rows)] = frozenset(
            p + j for j in range(len(rows)) if (entering & z) >> j & 1)
        expected_corrals.append(corral(tuple(step['next'])))

    def tie_rule(tied, state):
        vertices, point = state
        if not any(point):
            return frozenset()
        key = frozenset(inst.lower_set(v) for v in vertices)
        chosen = choices[key]
        assert chosen <= frozenset(tied)
        return chosen

    result = wolfe(inst, inst.vertex(frozenset()), tie_rule, record=True)
    assert result['terminated']
    assert result['major_cycles'] == len(trace) + 1
    unique = sum(not entry['tied'] for entry in result['trace'])
    assert unique == 1 + sum(all(gamma(step['rows'])) for step in trace)
    for entry, expected in zip(result['trace'][1:], expected_corrals):
        assert frozenset(entry['corral']) == expected
    point = inst.vertex(frozenset())
    minimum_gap = None
    minimum_objective = None
    for entry in result['trace']:
        objective = inst.ip(point, point)  # half the squared base-polytope norm
        assert 4 * objective > 1
        minimum_objective = (objective if minimum_objective is None else
                             min(minimum_objective, objective))
        gap = 2 * (inst.ip(point, point) - inst.ip(point, entry['entering']))
        assert gap > c + 1
        minimum_gap = gap if minimum_gap is None else min(minimum_gap, gap)
        points = [inst.vertex(S) for S in entry['corral']]
        coeff = affine_minimum(inst, points)
        assert coeff is not None and all(x > 0 for x in coeff)
        point = combine(points, coeff, k)
    assert not any(point)
    return {'c': c, 'cycles': result['major_cycles'], 'unique_calls': unique,
            'terminal_origin': not any(result['point']),
            'minimum_base_objective': str(minimum_objective),
            'minimum_base_oracle_gap': str(minimum_gap)}


def solve(k, c):
    policy = {}
    descents = 0

    @lru_cache(None)
    def value(rows):
        nonlocal descents
        if len(rows) == k:
            return 0, 0
        if not rows:
            u, cost = value((1,))
            return u + 1, cost - 1
        g = gamma(rows)
        zeros, negative = masks(g)

        # A descent between two unique non-growth calls forces a zero next.
        if not zeros and negative:
            nu = negative.bit_length() - 1
            next_rows = transition(rows, negative)
            z1, neg1 = masks(gamma(next_rows))
            if not z1 and neg1 and neg1.bit_length() - 1 < nu:
                after = transition(next_rows, neg1)
                assert gamma(after)[nu] == 0
                descents += 1

        subset, best = zeros, (-1, -10**10)
        while True:
            entering = negative | subset
            next_rows = transition(rows, entering)
            u, cost = value(next_rows)
            score = u + (zeros == 0), cost - 1
            if score > best:
                best = score
                policy[rows] = entering
            if subset == 0:
                break
            subset = (subset - 1) & zeros
        return best

    optimum = value(())
    trace, rows, burst = [], (1,), 0
    while len(rows) < k:
        g = gamma(rows)
        burst = burst + 1 if all(g) else 0
        assert burst <= max(1, len(rows) - 1)
        entering = policy[rows]
        next_rows = transition(rows, entering)
        trace.append({'rows': rows, 'gamma': g, 'entering': entering,
                      'next': next_rows})
        if not entering:
            burst = 0
        rows = next_rows
    assert len(trace) + 1 == -optimum[1]
    replay = geometric_replay(k, trace, c)
    assert replay['unique_calls'] == optimum[0]
    result = {'k': k, 'max_unique_calls': optimum[0],
              'cycles_of_shortest_maximizer': -optimum[1],
              'reachable_states': value.cache_info().currsize,
              'verified_descents': descents, 'geometric_replay': replay,
              'trace': trace}
    value.cache_clear()
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-k', type=int, default=8)
    parser.add_argument('--c', type=int, default=10)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    assert args.c >= 10
    rows = []
    for k in range(2, args.max_k + 1):
        result = solve(k, args.c)
        rows.append(result)
        print(json.dumps({key: val for key, val in result.items() if key != 'trace'}),
              flush=True)
    if args.output:
        args.output.write_text(json.dumps(rows, indent=2) + '\n')

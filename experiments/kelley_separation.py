"""Exact primal certificates for the global/component cutting-plane separation.

The Wolfe engine supplies candidate trials. This audit checks the epigraph
master's complete primal/dual KKT certificate against *all* retained planes,
as well as the direct separable function oracle and the two-query component
model. No floating-point optimization or binary counter formula is used to
certify a master solution.
"""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path

from random_ties import Instance, affine_minimum, all_lower, combine, wolfe


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), F(0))


def oracle(z, c):
    slope = tuple(1 if x > 0 else -c ** (j + 1)
                  for j, x in enumerate(z))
    value = sum((max(x, -c ** (j + 1) * x)
                 for j, x in enumerate(z)), F(0))
    assert dot(slope, z) == value
    return value, slope


def component_master(known):
    """Solve each scalar quadratic plus max of known homogeneous planes."""
    trial = []
    for slopes in known:
        lo, hi = min(slopes), max(slopes)
        trial.append(F(-lo if lo > 0 else -hi if hi < 0 else 0))
    return tuple(trial)


def audit(k, c):
    inst = Instance(k, c)
    initial = tuple(F(1) for _ in range(k))
    f0, slope0 = oracle(initial, c)
    assert slope0 == initial and f0 + dot(initial, initial) / 2 == F(3 * k, 2)
    result = wolfe(inst, initial, all_lower, record=True)
    assert result['terminated']
    history = {slope0}
    support = [slope0]
    weights = [F(1)]
    y = initial
    counts = {'masters': 0, 'epigraph_inequalities': 0,
              'complementarity_equalities': 0}
    min_error = min_gap = None
    # Include the final zero-gap certification query as a separate master.
    for m in range(len(result['trace']) + 1):
        z = tuple(-x for x in y)
        norm = dot(y, y)
        t = -norm
        assert all(w > 0 for w in weights) and sum(weights) == 1
        assert all(v in history for v in support)
        assert combine(support, weights, k) == y
        assert all(z[j] + sum(w * v[j] for w, v in zip(weights, support)) == 0
                   for j in range(k))
        assert all(dot(v, z) <= t for v in history)
        assert all(dot(v, z) == t for v in support)
        assert dot(z, z) / 2 + t == -norm / 2
        counts['masters'] += 1
        counts['epigraph_inequalities'] += len(history)
        counts['complementarity_equalities'] += len(support)
        value, slope = oracle(z, c)
        error, gap = value + dot(z, z) / 2, value - t
        assert value >= sum(abs(x) for x in z)
        if m == len(result['trace']):
            assert all(x == 0 for x in z) and error == gap == 0
            break
        assert norm > F(4, 81) and error > F(2, 9) and gap > F(2, 9)
        min_error = error if min_error is None else min(min_error, error)
        min_gap = gap if min_gap is None else min(min_gap, gap)
        step = result['trace'][m]
        assert slope == step['entering'] and slope not in history
        history.add(slope)
        support = [inst.vertex(S) for S in step['corral']]
        weights = affine_minimum(inst, support)
        assert weights is not None
        y = combine(support, weights, k)

    known = [{a} for a in slope0]
    first = component_master(known)
    assert first == tuple(-x for x in initial)
    _, second_slope = oracle(first, c)
    for j, a in enumerate(second_slope):
        known[j].add(a)
        assert known[j] == {1, -c ** (j + 1)}
    final = component_master(known)
    assert not any(final) and oracle(final, c)[0] == 0
    additions = result['major_cycles']
    assert additions == 2 ** (k - 1)
    assert len(history) == additions + 1
    return {'k': k, 'c': c, 'global_cut_additions': additions,
            'global_queries_including_initial_and_final': additions + 2,
            'component_queries_including_initial_and_final': 3,
            'component_planes': sum(map(len, known)),
            'minimum_nonterminal_objective_error': str(min_error),
            'minimum_nonterminal_model_gap': str(min_gap), **counts}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-k', type=int, default=8)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    rows = []
    for c in (3, 4, 10):
        for k in range(1, args.max_k + 1):
            row = audit(k, c)
            rows.append(row)
            print(json.dumps(row), flush=True)
    if args.output:
        args.output.write_text(json.dumps({'runs': rows}, indent=2) + '\n')

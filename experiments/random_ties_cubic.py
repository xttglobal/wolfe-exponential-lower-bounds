"""Exact distribution audit for the cubic fresh-tie lower bound.

Check the conditional top-layer comparison against every lower trajectory
through size four, and the resulting phase comparison at every triangular
entry with gamma=e_0 through size six. The lower comparison is a random
graph count, not the binary counter or the Wolfe implementation.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from pathlib import Path

from untied_control import gamma, masks, transition
from random_ties_tail import outcomes, binomial_law, check_domination


def entries(n):
    for bits in product(*(range(1 << (j - 1)) for j in range(1, n))):
        yield (1,) + tuple(1 | (v << 1) | (1 << j)
                           for j, v in enumerate(bits, 1))


def convolution(a, b):
    result = defaultdict(F)
    for x, p in a.items():
        for y, q in b.items():
            result[x + y] += p * q
    return dict(result)


def graph_law(n, bias):
    # J counts selected source vertices; W counts available outgoing edges.
    joint = {(0, 0): F(1)}
    for i in range(1, n):
        nxt = defaultdict(F)
        for (j, w), p in joint.items():
            nxt[j, w] += p * (1 - bias)
            nxt[j + 1, w + n - 1 - i] += p * bias
        joint = nxt
    law = defaultdict(F)
    for (j, w), p in joint.items():
        for edges, q in binomial_law(w, bias ** 2).items():
            law[1 + j + edges] += p * q
    return dict(law)


def conditional_audit(max_lower, bias):
    checked = trajectories = 0
    for n in range(1, max_lower + 1):
        for entry in entries(n):
            def visit(rows, unexposed, path, heads):
                nonlocal checked, trajectories
                for entering, _ in outcomes(rows, bias, False):
                    pivot = entering.bit_length() - 1
                    next_heads = heads + int(bool(entering and unexposed >> pivot & 1))
                    next_unexposed = unexposed & ((1 << pivot) - 1) if entering else 0
                    next_path = path + ((rows, entering),)
                    if entering:
                        visit(transition(rows, entering), next_unexposed,
                              next_path, next_heads)
                        continue
                    trajectories += 1

                    @lru_cache(None)
                    def top_law(i, stored):
                        if i == len(next_path):
                            return {0: F(1)}
                        state, _ = next_path[i]
                        gt = 1 - sum(x for r, x in enumerate(gamma(state))
                                     if stored >> r & 1)
                        select = F(1) if gt < 0 else bias if gt == 0 else F(0)
                        result = defaultdict(F)
                        if select < 1:
                            for g, p in top_law(i + 1, stored).items():
                                result[g] += (1 - select) * p
                        if select:
                            for refresh, w in outcomes(state, bias, False):
                                for g, p in top_law(i + 1, refresh).items():
                                    result[g + 1] += select * w * p
                        return dict(result)

                    target = binomial_law(next_heads, bias ** 2)
                    # Initial top coin is conditioned to be noncounting.
                    for extra in range(1 << (n - 1)):
                        old_row = 1 | (extra << 1)
                        check_domination(top_law(1, old_row), target)
                        checked += 1
                    # Initial top coin is counting; its old row is discarded.
                    refreshed = defaultdict(F)
                    for stored, w in outcomes(entry, bias, False):
                        for g, p in top_law(1, stored).items():
                            refreshed[g] += w * p
                    check_domination(dict(refreshed), target)
                    checked += 1
            visit(entry, ((1 << n) - 1) & ~1, (), 0)
    return {'bias': str(bias), 'max_lower_window': max_lower,
            'lower_trajectories': trajectories, 'conditional_comparisons': checked}


def phase_audit(max_n, bias):
    @lru_cache(None)
    def law(rows):
        result = defaultdict(F)
        for entering, w in outcomes(rows, bias, False):
            after = law(transition(rows, entering)) if entering else {0: F(1)}
            for t, p in after.items():
                result[t + 1] += w * p
        return dict(result)

    rows = []
    for n in range(1, max_n + 1):
        target = graph_law(n, bias)
        target_mean = sum(t * p for t, p in target.items())
        expected = 1 + bias * (n - 1) + bias ** 3 * (n - 1) * (n - 2) / 2
        assert target_mean == expected
        count = 0
        for entry in entries(n):
            check_domination(law(entry), target)
            count += 1
        rows.append({'window': n, 'bias': str(bias), 'entry_states': count,
                     'comparison_mean': str(target_mean),
                     'cached_phase_states': law.cache_info().currsize})
    return rows


def full_saved_audit(bias):
    saved = json.loads(Path('experiments/random-ties-tail-output.json').read_text())
    target = {1: F(1)}
    checked = 0
    max_k = max(r['k'] for r in saved['full_runs'])
    for k in range(2, max_k + 1):
        target = convolution(target, graph_law(k - 1, bias))
        actual = next(r for r in saved['full_runs']
                      if r['k'] == k and r['bias'] == str(bias) and not r['dependent'])
        distribution = {int(t): F(p) for t, p in actual['distribution'].items()}
        check_domination(distribution, target)
        assert target.get(k, 0) == distribution.get(k, 0)
        checked += 1
    return checked


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-window', type=int, default=6)
    parser.add_argument('--max-lower-trace', type=int, default=4)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    data = {'conditional': [], 'phases': [], 'full_saved': []}
    for bias in (F(1, 3), F(1, 2), F(2, 3)):
        row = conditional_audit(args.max_lower_trace, bias)
        data['conditional'].append(row)
        print(json.dumps(row), flush=True)
        rows = phase_audit(args.max_window, bias)
        data['phases'].extend(rows)
        for row in rows:
            print(json.dumps(row), flush=True)
        count = full_saved_audit(bias)
        data['full_saved'].append({'bias': str(bias), 'distributions': count})
    if args.output:
        args.output.write_text(json.dumps(data, indent=2) + '\n')

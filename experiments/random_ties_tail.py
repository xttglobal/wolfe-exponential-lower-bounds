"""Exact distribution checks for the binomial lower bound on fresh ties.

Checks every triangular state through a supplied dimension, not only naturally
reached states. Also checks the complete run and the exact fastest-run atom.
The dependent policy uses probabilities depending on the state and earlier
tie choices in the same call, all bounded below by the specified bias.
"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb
import json
from pathlib import Path

from untied_control import gamma, masks, transition


def outcomes(rows, bias, dependent):
    g = gamma(rows)
    zeros, negative = masks(g)
    branches = [(0, F(1))]
    for j in range(len(rows)):
        if not (zeros >> j & 1):
            continue
        next_branches = []
        for chosen, probability in branches:
            # Both branches have positive probability, and the probability
            # changes with earlier outcomes and with the triangular state.
            parity = (chosen.bit_count() + sum(rows) + j) % 2
            p = (1 + bias) / 2 if dependent and parity else bias
            next_branches.append((chosen, probability * (1 - p)))
            next_branches.append((chosen | (1 << j), probability * p))
        branches = next_branches
    assert sum(p for _, p in branches) == 1
    return [(negative | chosen, probability) for chosen, probability in branches]


def binomial_law(n, bias, offset=0):
    return {offset + j: F(comb(n, j)) * bias ** j * (1 - bias) ** (n - j)
            for j in range(n + 1)}


def check_domination(actual, lower):
    assert sum(actual.values()) == sum(lower.values()) == 1
    left = right = F(0)
    for t in range(max(max(actual), max(lower)) + 1):
        left += actual.get(t, 0)
        right += lower.get(t, 0)
        assert left <= right, (t, left, right)


def phase_audit(max_n, bias, dependent):
    @lru_cache(None)
    def law(rows):
        result = {}
        for entering, probability in outcomes(rows, bias, dependent):
            after = {0: F(1)} if not entering else law(transition(rows, entering))
            for t, weight in after.items():
                result[t + 1] = result.get(t + 1, F(0)) + probability * weight
        return result

    checked = 0
    for n in range(1, max_n + 1):
        for lower in product(*(range(1 << j) for j in range(n))):
            rows = tuple((1 << j) | bits for j, bits in enumerate(lower))
            zeros, _ = masks(gamma(rows))
            check_domination(law(rows), binomial_law(zeros.bit_count(), bias, 1))
            checked += 1
    return {'states': checked, 'max_window': max_n, 'bias': str(bias),
            'dependent': dependent, 'cached_states': law.cache_info().currsize}


def full_audit(k, bias, dependent):
    @lru_cache(None)
    def law(rows):
        if len(rows) == k:
            return {0: F(1)}
        result = {}
        for entering, probability in outcomes(rows, bias, dependent):
            after = law(transition(rows, entering))
            for t, weight in after.items():
                result[t + 1] = result.get(t + 1, F(0)) + probability * weight
        return result

    result = law(())
    trials = (k - 1) * (k - 2) // 2
    check_domination(result, binomial_law(trials, bias, k))
    fastest = result.get(k, F(0))
    assert fastest <= (1 - bias) ** trials
    if not dependent:
        assert fastest == (1 - bias) ** trials
    return {'k': k, 'bias': str(bias), 'dependent': dependent,
            'states': law.cache_info().currsize,
            'expected_cycles': str(sum(t * p for t, p in result.items())),
            'fastest_run_probability': str(fastest),
            'distribution': {str(t): str(p) for t, p in sorted(result.items())}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-window', type=int, default=5)
    parser.add_argument('--max-k', type=int, default=6)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    data = {'phases': [], 'full_runs': []}
    for bias in (F(1, 3), F(1, 2), F(2, 3)):
        for dependent in (False, True):
            row = phase_audit(args.max_window, bias, dependent)
            data['phases'].append(row)
            print(json.dumps({'phase_audit': row}), flush=True)
            for k in range(2, args.max_k + 1):
                row = full_audit(k, bias, dependent)
                data['full_runs'].append(row)
                print(json.dumps({key: val for key, val in row.items()
                                  if key != 'distribution'}), flush=True)
    if args.output:
        args.output.write_text(json.dumps(data, indent=2) + '\n')

"""Independent exact full-memory runs, without a Wolfe correction engine.

Solve each generated-hull quadratic by enumerating affinely independent
supports and checking its complete KKT certificate. Work in the ambient
matching/star coordinates, or the box coordinates for composite Kelley.
No existing trajectory, projection, counter, or random-chain code is imported.
This finite check complements, and does not prove, the all-dimensional results.
"""

import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), F(0))


def solve(matrix, rhs):
    """Exact Gaussian elimination; None means the support is dependent."""
    n = len(rhs)
    rows = [[F(x) for x in row] + [F(b)]
            for row, b in zip(matrix, rhs)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        scale = rows[j][j]
        rows[j] = [v / scale for v in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                scale = rows[i][j]
                rows[i] = [a - scale * b for a, b in zip(rows[i], rows[j])]
    return tuple(row[-1] for row in rows)


def hull_minimum(history, dimension):
    """Find and certify the unique convex quadratic minimizer from scratch."""
    candidates = 0
    for size in range(1, min(dimension + 1, len(history)) + 1):
        for ids in combinations(range(len(history)), size):
            candidates += 1
            vertices = [history[i] for i in ids]
            # G lambda - eta 1 = 0, 1^T lambda = 1. The augmented
            # system also covers a support whose affine hull contains zero.
            system = [[dot(v, w) for w in vertices] + [F(-1)]
                      for v in vertices]
            system.append([F(1)] * size + [F(0)])
            solution = solve(system, [F(0)] * size + [F(1)])
            if solution is None or any(w < 0 for w in solution[:-1]):
                continue
            weights = solution[:-1]
            y = tuple(sum((w * v[j] for w, v in zip(weights, vertices)), F(0))
                      for j in range(len(vertices[0])))
            norm = dot(y, y)
            if all(dot(v, y) >= norm for v in history):
                assert sum(weights) == 1 and solution[-1] == norm
                assert all(dot(v, y) == norm for v in vertices)
                return y, ids, weights, candidates
    raise AssertionError('No certified minimizer among enumerated supports')


def embed(x, geometry):
    if geometry == 'matching':
        return tuple(a for v in x for a in (v, -v))
    if geometry == 'star':
        return (sum(x),) + tuple(-v for v in x)
    assert geometry == 'box'
    return tuple(x)


def oracle(y, k, c, geometry):
    if geometry == 'matching':
        prices = [y[2*j] - y[2*j+1] for j in range(k)]
    elif geometry == 'star':
        prices = [y[0] - y[j+1] for j in range(k)]
    else:
        prices = y
    corner = tuple(F(-c**(j+1) if p >= 0 else 1)
                   for j, p in enumerate(prices))
    return corner, embed(corner, geometry)


def audit(k, c, geometry):
    history = [embed((F(1),) * k, geometry)]
    y = history[0]
    cycles = candidates = masters = inequalities = 0
    min_nonterminal_squared_norm = dot(y, y)
    while True:
        corner, entering = oracle(y, k, c, geometry)
        norm = dot(y, y)
        if dot(entering, y) >= norm:
            assert not any(y)
            break
        assert norm > F(4, 81)
        min_nonterminal_squared_norm = min(min_nonterminal_squared_norm, norm)
        # This formula is an expected value only: it never drives a step.
        expected = (F(-c),) + tuple(
            F(1 if cycles >> (k-1-j) & 1 else -c**(j+1))
            for j in range(1, k))
        assert corner == expected
        assert entering not in history
        if geometry == 'box':
            z = tuple(-v for v in y)
            h = sum(max(v, -c**(j+1)*v) for j, v in enumerate(z))
            assert h + norm / 2 > F(2, 9)
            assert h + norm > F(2, 9)
        history.append(entering)
        y, ids, weights, count = hull_minimum(history, k)
        candidates += count
        masters += 1
        inequalities += len(history)
        if geometry == 'box':
            # Direct epigraph feasibility, dual feasibility, stationarity,
            # and complementary slackness for the global Kelley master.
            z = tuple(-v for v in y)
            t = max(dot(v, z) for v in history)
            assert t == -dot(y, y)
            assert all(dot(history[i], z) == t for i in ids)
            assert all(z[j] + sum(w * history[i][j]
                       for i, w in zip(ids, weights)) == 0 for j in range(k))
        cycles += 1
        assert cycles <= 2 ** k  # Fail finite unexpected trajectories.
    assert cycles == 2 ** (k - 1)
    return dict(k=k, c=c, geometry=geometry, improving_calls=cycles,
                certified_masters=masters, enumerated_supports=candidates,
                history_inequalities=inequalities,
                minimum_nonterminal_squared_norm=str(min_nonterminal_squared_norm))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-k', type=int, default=4)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    assert args.max_k >= 1
    runs = []
    for geometry in ('matching', 'star', 'box'):
        for c in (3, 4, 10):
            for k in range(1, args.max_k + 1):
                row = audit(k, c, geometry)
                runs.append(row)
                print(json.dumps(row), flush=True)
    report = dict(method='Exact support enumeration; no Wolfe engine imports',
                  runs=runs, passed=True)
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + '\n')

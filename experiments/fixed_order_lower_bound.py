"""Check the fixed-order lower bound using exact arithmetic.

Independently implements the chain using bitmasks and records full phase
states. Checks the prefix identities and exact alternation underlying the
proof, compares counts to the existing chain, and cross-checks small cases
against the geometric Wolfe engine on the base polytope itself.
"""
from functools import lru_cache
from itertools import product
from fractions import Fraction
import argparse
import json


def gamma(rows):
    result = []
    for i, row in enumerate(rows):
        assert row.bit_length() == i + 1
        result.append(1 - sum(result[j] for j in range(i) if row >> j & 1))
    return tuple(result)


@lru_cache(None)
def phase(word):
    if not word:
        return (1,), (1,), (((1,), None),)
    old_end = phase(word[1:])[1]
    entry = tuple([1] + [(r << 1) | 1 for r in old_end])
    rows = list(entry)
    trace = []
    while True:
        g = gamma(rows)
        entering = sum(1 << i for i in range(1, len(rows))
                       if g[i] < 0 or (g[i] == 0 and word[i - 1]))
        nu = entering.bit_length() - 1 if entering else None
        trace.append((tuple(rows), nu))
        if nu is None:
            break
        rows[nu] = entering
        assert len(trace) <= 2 ** len(word)
    return entry, tuple(rows), tuple(trace)


def audit_words(max_length):
    from tie_vectors import phase_lengths
    checked = transitions = 0
    for length in range(max_length + 1):
        total = 0
        for word in product((0, 1), repeat=length):
            entry, end, trace = phase(word)
            count = len(trace)
            assert count >= 2 ** sum(word)
            assert count == phase_lengths(length + 2, (0, 0) + word)[-1]
            total += count
            transitions += count
            if word:
                lower_entry, lower_end, lower_trace = phase(word[:-1])
                assert entry[:-1] == lower_entry
                assert end[:-1] == lower_end
                projected = tuple((rows[:-1], nu) for rows, nu in trace
                                  if nu != length)
                assert projected == lower_trace
                assert count >= len(lower_trace)
                if word[-1]:
                    assert count == 2 * len(lower_trace)
                    assert all(nu == length for _, nu in trace[::2])
                    assert all(nu != length for _, nu in trace[1::2])
            checked += 1
        assert Fraction(total, 2 ** length) >= Fraction(3, 2) ** length
    return {'words': checked, 'phase_calls': transitions,
            'max_word_length': max_length}


def audit_geometry(max_k, c):
    from base_polytope_wolfe import wolfe_base
    from base_polytope_audit import family, tie_order
    checked = 0
    for k in range(2, max_k + 1):
        total = 0
        n, func, _, _ = family(k, c)
        for tau in product((0, 1), repeat=k):
            expected = 1 + sum(len(phase(tau[k - j:])[2])
                               for j in range(k - 1))
            bound = 1 + sum(2 ** sum(tau[k - j:]) for j in range(k - 1))
            result = wolfe_base(n, func, start=list(range(n)),
                                tie=tie_order(k, tau), max_cycles=2 ** k)
            assert result['terminated']
            assert result['major_cycles'] == expected >= bound
            total += expected
            checked += 1
        assert Fraction(total, 2 ** k) >= 2 * Fraction(3, 2) ** (k - 1) - 1
    return {'geometric_runs': checked, 'max_k': max_k, 'c': c}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-word-length', type=int, default=10)
    parser.add_argument('--geometry-max-k', type=int, default=6)
    parser.add_argument('--c', type=int, default=10)
    args = parser.parse_args()
    assert args.c >= 10
    print(json.dumps({'chain': audit_words(args.max_word_length),
                      'geometry': audit_geometry(args.geometry_max_k, args.c)},
                     indent=2))

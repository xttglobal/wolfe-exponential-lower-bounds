"""Exact audit of charging first effective lower coins to top opportunities.

The initial lower gammas are e_0; a forced first top update samples its row
from the lower zeros. Track lower coordinates whose first effective coin has
not yet been exposed. Each counted such coin that belongs to the currently
stored top row creates a pending opportunity. It must encounter an eligible
top before another first effective lower coin (including at growth).
"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from pathlib import Path

from untied_control import gamma, transition
from random_ties_tail import outcomes


def audit(max_n, bias):
    @lru_cache(None)
    def remaining(rows, unexposed, pending):
        g = gamma(rows)
        n = len(rows)
        top = n - 1
        assert all(g[j] == 0 for j in range(top) if unexposed >> j & 1)
        opportunity = pending and g[top] <= 0
        still_pending = pending and not opportunity
        # expected remaining top updates, triggers, charged selections
        answer = [F(0), F(0), F(0)]
        for entering, weight in outcomes(rows, bias, False):
            pivot = entering.bit_length() - 1
            if pivot == top:
                nxt = remaining(transition(rows, entering), unexposed,
                                still_pending)
                local = (1, 0, int(opportunity))
            else:
                next_unexposed = unexposed & ((1 << pivot) - 1) if entering else 0
                if next_unexposed != unexposed:
                    assert not still_pending, (rows, unexposed, entering)
                trigger = bool(entering and (unexposed & (1 << pivot))
                               and (rows[top] & (1 << pivot)))
                if not entering:
                    assert not still_pending
                    nxt = (F(0), F(0), F(0))
                else:
                    assert not (still_pending and trigger)
                    nxt = remaining(transition(rows, entering), next_unexposed,
                                    still_pending or trigger)
                local = (0, int(trigger), 0)
            for j in range(3):
                answer[j] += weight * (local[j] + nxt[j])
        assert answer[0] >= answer[2] >= bias * answer[1]
        return tuple(answer)

    result = []
    for n in range(2, max_n + 1):
        z = n - 2
        unexposed = ((1 << (n - 1)) - 1) & ~1
        top_bit = 1 << (n - 1)
        entries = 0
        minimum_top = None
        for interior in product(*(range(1 << (j - 1)) for j in range(1, n - 1))):
            lower = (1,) + tuple(1 | (bits << 1) | (1 << j)
                                 for j, bits in enumerate(interior, 1))
            assert gamma(lower) == (1,) + (0,) * (n - 2)
            mean = [F(0), F(0), F(0)]
            subset = unexposed
            while True:
                s = subset.bit_count()
                weight = bias ** s * (1 - bias) ** (z - s)
                values = remaining(lower + (top_bit | subset,), unexposed, False)
                for j in range(3):
                    mean[j] += weight * values[j]
                if not subset:
                    break
                subset = (subset - 1) & unexposed
            assert mean[1] == bias ** 2 * z, (n, lower, mean)
            assert mean[0] >= mean[2] >= bias ** 3 * z
            minimum_top = mean[0] if minimum_top is None else min(minimum_top, mean[0])
            entries += 1
        row = {'window': n, 'bias': str(bias), 'lower_entry_states': entries,
               'expected_triggers': str(bias ** 2 * z),
               'top_update_lower_bound_after_first_refresh': str(bias ** 3 * z),
               'minimum_expected_top_updates_after_first_refresh': str(minimum_top),
               'audited_augmented_states_cumulative': remaining.cache_info().currsize}
        result.append(row)
        print(json.dumps(row), flush=True)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-n', type=int, default=6)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    rows = []
    for bias in (F(1, 3), F(1, 2), F(2, 3)):
        rows.extend(audit(args.max_n, bias))
    if args.output:
        args.output.write_text(json.dumps(rows, indent=2) + '\n')

"""Exact certificates for permanent-memory full correction on the counters.

Replay the general rational Wolfe engine. At every completed iterate check
membership in the hull of the history and all first-order inequalities for
that hull. Together these certify its exact quadratic minimizer; no numerical
quadratic optimizer is used. Also check the fixed additive-accuracy bound.
"""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path

from random_ties import Instance, affine_minimum, all_lower, combine, wolfe


def audit(k, c, metric):
    inst = Instance(k, c, metric)
    start = inst.vertex(frozenset())
    result = wolfe(inst, start, all_lower, record=True)
    assert result['terminated']
    assert result['major_cycles'] == 2 ** (k - 1)
    history = {start}
    point = start
    inequalities = 0
    min_nonterminal_norm = inst.ip(point, point)
    for step in result['trace']:
        norm = inst.ip(point, point)
        assert norm > F(4, 81)
        min_nonterminal_norm = min(min_nonterminal_norm, norm)
        entering = step['entering']
        assert entering not in history
        assert inst.ip(point, entering) < norm
        history.add(entering)
        corral = [inst.vertex(S) for S in step['corral']]
        assert all(v in history for v in corral)
        coeff = affine_minimum(inst, corral)
        assert coeff is not None and all(a > 0 for a in coeff)
        assert sum(coeff) == 1
        point = combine(corral, coeff, k)
        norm = inst.ip(point, point)
        assert all(inst.ip(point, v) >= norm for v in history)
        inequalities += len(history)
    assert not any(point)
    return {'k': k, 'c': c, 'metric': metric,
            'improving_oracle_calls': result['major_cycles'],
            'distinct_history_vertices': len(history),
            'history_optimality_inequalities': inequalities,
            'minimum_nonterminal_squared_norm': str(min_nonterminal_norm),
            'terminal_origin': True}


def fixed_order_boundary():
    """A fixed order for which Wolfe does not fully optimize the history."""
    inst = Instance(6, 10)
    counting = frozenset((2, 4))  # zero-based tie vector (u,u,l,u,l,u)
    result = wolfe(inst, inst.vertex(frozenset()),
                   lambda tied, state: frozenset(tied) & counting, record=True)
    history = {inst.vertex(frozenset())}
    for m, step in enumerate(result['trace'], 1):
        history.add(step['entering'])
        corral = [inst.vertex(S) for S in step['corral']]
        coeff = affine_minimum(inst, corral)
        assert coeff is not None and all(a > 0 for a in coeff)
        point = combine(corral, coeff, inst.k)
        norm = inst.ip(point, point)
        for old in sorted(history):
            if inst.ip(point, old) < norm:
                return {'k': 6, 'c': 10, 'tie_word': 'uululu',
                        'completed_cycle': m,
                        'corral_lower_sets': [sorted(S) for S in step['corral']],
                        'old_lower_set': sorted(inst.lower_set(old)),
                        'old_vertex_improvement': str(norm - inst.ip(point, old)),
                        'point': [str(x) for x in point]}
    raise AssertionError('Expected the full-memory equivalence to fail')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-k', type=int, default=8)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    rows = []
    for c in (3, 10):
        for metric in ('matching', 'star'):
            for k in range(1, args.max_k + 1):
                row = audit(k, c, metric)
                rows.append(row)
                print(json.dumps(row), flush=True)
    boundary = fixed_order_boundary()
    print(json.dumps({'fixed_order_boundary': boundary}), flush=True)
    if args.output:
        args.output.write_text(json.dumps({'deterministic_runs': rows,
                                          'fixed_order_boundary': boundary},
                                         indent=2) + '\n')

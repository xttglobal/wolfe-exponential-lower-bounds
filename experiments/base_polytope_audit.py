"""Exact rational audit for the base-polytope sections of the paper.

Reproduces every number quoted in Sections "Base polytopes and the greedy
oracle", "Two-element blocks: the box reduction" and "An exponential family
of base polytopes".

Run:  python3 -B experiments/base_polytope_audit.py           (default depth)
      python3 -B experiments/base_polytope_audit.py --max-k 9 --full-tau 8
Output: JSON on stdout.
"""
from fractions import Fraction as F
from itertools import product, permutations
import argparse
import json
import random
import statistics

from base_polytope_wolfe import (wolfe_base, greedy, vertex_of_order, all_vertices,
                                 local_submodular_violations, submodular_violations)
from dual_certificates import dot, solve_square


# --------------------------------------------------------------- the family

def family(k, c):
    """f_{k,c} of equation (eq:family): blocks {2j, 2j+1} = {a_j, b_j}."""
    n = 2 * k
    A = [F(1)] * k
    B = [F(c) ** j for j in range(1, k + 1)]

    def f(S):
        S = frozenset(S)
        total = F(0)
        for j in range(k):
            a, b = 2 * j, 2 * j + 1
            ha, hb = a in S, b in S
            if ha and hb:
                continue
            if ha:
                total += A[j]
            elif hb:
                total += B[j]
        return total
    return n, f, A, B


def tie_order(k, tau):
    """Ground-set order realising the tie vector tau; tau[j]=1 means 'choose l'."""
    order = []
    for j in range(k):
        order += [2 * j + 1, 2 * j] if tau[j] else [2 * j, 2 * j + 1]
    return order


def phi(k, x):
    """Block reduction map: Phi(x)_j = x_{a_j} - sigma_j/2, here sigma_j = 0."""
    return [x[2 * j] for j in range(k)]


def bits(x):
    x = F(x)
    return max(x.numerator.bit_length(), x.denominator.bit_length())


# ------------------------------------------------------------- the checks

def check_reduction(trials, seed):
    """Lemma lem:blocks on random direct sums of two-element blocks."""
    rng = random.Random(seed)
    checked = 0
    for _ in range(trials):
        k = rng.randint(1, 4)
        n = 2 * k
        A = [F(rng.randint(-20, 20), rng.choice([1, 2, 4])) for _ in range(k)]
        Bv = [F(rng.randint(-20, 20), rng.choice([1, 2, 4])) for _ in range(k)]
        sig = [F(rng.randint(-20, 20), rng.choice([1, 2, 4])) for _ in range(k)]
        for j in range(k):                       # enforce submodularity
            if A[j] + Bv[j] < sig[j]:
                sig[j] = A[j] + Bv[j]

        def f(S, A=A, Bv=Bv, sig=sig, k=k):
            S = frozenset(S)
            t = F(0)
            for j in range(k):
                a, b = 2 * j, 2 * j + 1
                ha, hb = a in S, b in S
                if ha and hb:
                    t += sig[j]
                elif ha:
                    t += A[j]
                elif hb:
                    t += Bv[j]
            return t
        assert not local_submodular_violations(n, f)
        verts = all_vertices(n, f)
        lo = [sig[j] / 2 - Bv[j] for j in range(k)]
        hi = [A[j] - sig[j] / 2 for j in range(k)]
        # (1) B(f) is the product of the segments, and Phi maps vertices to box corners
        box = {tuple(lo[j] if s[j] else hi[j] for j in range(k))
               for s in product([0, 1], repeat=k)}
        assert {tuple(v[2 * j] - sig[j] / 2 for j in range(k)) for v in verts} <= box
        # (2) the inner-product identity, with the constant C
        C = sum((sig[j] ** 2 / 2 for j in range(k)), F(0))
        for _ in range(6):
            x, y = rng.choice(verts), rng.choice(verts)
            px = [x[2 * j] - sig[j] / 2 for j in range(k)]
            py = [y[2 * j] - sig[j] / 2 for j in range(k)]
            assert dot(x, y) == 2 * dot(px, py) + C
        # (4) the oracle's block output
        for _ in range(6):
            y = [F(rng.randint(-30, 30), rng.choice([1, 2, 3])) for _ in range(n)]
            v = greedy(n, f, y)
            for j in range(k):
                py = y[2 * j] - (y[2 * j] + y[2 * j + 1]) / 2
                if py > 0:
                    assert v[2 * j] - sig[j] / 2 == lo[j]
                elif py < 0:
                    assert v[2 * j] - sig[j] / 2 == hi[j]
        checked += 1
    return checked


def main_counts(max_k, cs):
    out = []
    for c in cs:
        for k in range(1, max_k + 1):
            n, f, A, B = family(k, c)
            assert not local_submodular_violations(n, f)
            if n <= 8:
                assert not submodular_violations(n, f, limit=1)
            tau_all_l = tuple([1] * k)
            order = tie_order(k, tau_all_l)
            start = list(range(n))            # gives v_{a_j} = A_j = 1
            v0 = vertex_of_order(n, f, start)
            assert all(v0[2 * j] == F(1) for j in range(k))
            r = wolfe_base(n, f, start=start, tie=order,
                           max_cycles=4 * 2 ** k, record=True)
            assert r['terminated']
            assert all(x == 0 for x in r['point']), 'terminal point is the origin'
            # the entering sequence is the binary counter
            counter_ok = True
            for i, t in enumerate(r['trace']):
                p = phi(k, t['entering'])
                if p[0] != -F(c) ** 1:
                    counter_ok = False
                    break
                for j in range(2, k + 1):
                    bit = (i >> (k - j)) & 1
                    want = F(1) if bit else -F(c) ** j
                    if p[j - 1] != want:
                        counter_ok = False
                        break
                if not counter_ok:
                    break
            # terminal corral and its weights
            weights = {}
            for v, w in zip(r['corral'], r['coefficients']):
                p = phi(k, v)
                low = tuple(j + 1 for j in range(k) if p[j] != F(1))
                weights[low] = str(w)
            expect = {}
            expect[()] = str(F(c, c + 1))
            for j in range(2, k + 1):
                expect[(1, j)] = str(F(1, 1 + c ** j))
            corral_ok = all(weights.get(key) == val for key, val in expect.items()
                            if key != (1,)) if k >= 1 else True
            mb = max([bits(x) for t in r['trace'] for x in t['coefficients']] +
                     [bits(t['squared_norm']) for t in r['trace']] + [1])
            # the opposite order
            r2 = wolfe_base(n, f, start=start, tie=tie_order(k, tuple([0] * k)),
                            max_cycles=4 * 2 ** k)
            out.append({'c': c, 'k': k, 'n': n, 'major_cycles': r['major_cycles'],
                        'expected': 2 ** (k - 1),
                        'binary_counter_confirmed': counter_ok,
                        'terminal_corral_size': len(r['corral']),
                        'terminal_weights_match': corral_ok,
                        'max_intermediate_bits': mb,
                        'max_input_value_bits': bits(sum(B, F(0))),
                        'opposite_order_cycles': r2['major_cycles']})
            assert r['major_cycles'] == 2 ** (k - 1), (c, k, r['major_cycles'])
            assert counter_ok, (c, k)
            assert r2['major_cycles'] == k, (c, k, r2['major_cycles'])
    return out


def start_scan(max_k, c):
    out = []
    for k in range(2, max_k + 1):
        n, f, A, B = family(k, c)
        order = tie_order(k, tuple([1] * k))
        vals = []
        for s in product([0, 1], repeat=k):
            st = []
            for j in range(k):
                st += [2 * j + 1, 2 * j] if s[j] else [2 * j, 2 * j + 1]
            r = wolfe_base(n, f, start=st, tie=order, max_cycles=8 * 2 ** k)
            if r['terminated']:
                vals.append(r['major_cycles'])
        out.append({'k': k, 'starts': len(vals), 'min': min(vals), 'max': max(vals)})
    return out


def tau_scan(max_k, c):
    out = []
    for k in range(4, max_k + 1):
        n, f, A, B = family(k, c)
        start = list(range(n))
        vals = []
        for tau in product([0, 1], repeat=k):
            r = wolfe_base(n, f, start=start, tie=tie_order(k, tau),
                           max_cycles=8 * 2 ** k)
            if r['terminated']:
                vals.append(r['major_cycles'])
        vals.sort()
        out.append({'k': k, 'tau_vectors': len(vals), 'min': vals[0], 'max': vals[-1],
                    'mean': round(statistics.mean(vals), 2),
                    'median': statistics.median(vals)})
    return out


def coupled_variant(max_k, c, delta_exp):
    """f + delta*[S meets {a_1..a_k}] is submodular and is not a direct sum."""
    out = []
    delta = F(1, 2 ** delta_exp)
    for k in range(3, max_k + 1):
        n, f0, A, B = family(k, c)
        T = frozenset(2 * j for j in range(k))

        def f(S, f0=f0, T=T, delta=delta):
            S = frozenset(S)
            return f0(S) + (delta if (S & T) else F(0))
        assert not local_submodular_violations(n, f)
        order = tie_order(k, tuple([1] * k))
        r = wolfe_base(n, f, start=list(range(n)), tie=order, max_cycles=40 * 2 ** k)
        base = wolfe_base(n, f0, start=list(range(n)), tie=order, max_cycles=4 * 2 ** k)
        out.append({'k': k, 'delta': str(delta), 'coupled_cycles': r['major_cycles'],
                    'direct_sum_cycles': base['major_cycles'],
                    'terminated': r['terminated']})
    return out


# ------------------------------- the repaired step of the all-k proof

def counter_state(c, k, m):
    """Bit data and scalars of the proof's counter state m."""
    d = lambda r: F(1) + F(c) ** r
    bit = {r: (m >> (k - r)) & 1 for r in range(2, k + 1)}
    B = [r for r in range(2, k + 1) if bit[r]]
    G = [r for r in range(2, k + 1) if not bit[r]]
    js = min(B) if B else k + 1
    q = js - 1
    D = sum((d(r) for r in range(1, q + 1)), F(0))
    Q = sum((d(r) ** 2 for r in range(1, q + 1)), F(0))
    E1 = sum((F(1) / d(be) for be in B), F(0))
    E2 = sum((F(1) / d(be) ** 2 for be in B), F(0))
    kappa = (D - Q * E1) / (1 + Q * E2)
    return d, B, G, js, q, D, Q, E1, E2, kappa


def telescoping_repair(ks, cs):
    """Check the argument that replaces the false 'sub-sum' justification in
    case (A) of the one-major-cycle lemma.

    Claim proved in the manuscript: for beta in B with r < beta < nu,
        1/d_beta + kappa/d_beta^2 < 1/d_{beta-1} - 1/d_beta,
    whence, summing, lambda_{S_r} > lambda_{S_nu}.  Both the sufficient
    inequality and the conclusion are checked at every reachable state.
    """
    suff = concl = 0
    for c in cs:
        for k in ks:
            for m in range(1, 2 ** (k - 1)):
                d, B, G, js, q, D, Q, E1, E2, kappa = counter_state(c, k, m)
                if not G:
                    continue
                nu = max(G)
                if nu <= js:
                    continue
                for r in G:
                    if r <= js or r >= nu:
                        continue
                    for be in B:
                        if r < be < nu:
                            assert (F(1) / d(be) + kappa / d(be) ** 2
                                    < F(1) / d(be - 1) - F(1) / d(be)), (c, k, m, r, be)
                            suff += 1
                    lhs = sum((F(1) / d(be) + kappa / d(be) ** 2
                               for be in B if r < be < nu), F(0))
                    assert lhs < F(1) / d(r) - F(1) / d(nu), (c, k, m, r)
                    concl += 1
    return {'sufficient_inequality_instances': suff,
            'conclusion_instances': concl,
            'all_hold': True}


# ---------------- box fast path, licensed by the block reduction lemma

def _affine_min(points):
    """Barycentric coefficients of the minimum-norm point of aff(points)."""
    anchor, rest = points[0], points[1:]
    if not rest:
        return [F(1)]
    diffs = [[a - b for a, b in zip(p, anchor)] for p in rest]
    block = [[dot(d, e) for e in diffs] for d in diffs]
    rhs = [-dot(d, anchor) for d in diffs]
    val = solve_square(block, rhs)
    if val is None:
        return None
    return [F(1) - sum(val, F(0))] + list(val)


def wolfe_box_form(l, u, start=None, tau=None, cap=10 ** 6):
    """Wolfe with the linopt rule for the minimum-norm point of prod_j [l_j,u_j].

    By Lemma "lem:blocks"(3) this is the same run, step for step, as
    `wolfe_base` on the direct sum with sigma_j = 0, A_j = u_j, B_j = -l_j.
    `tau[j]` true means the tie at y_j = 0 resolves to l_j.  Used only to make
    the deep tables affordable; `box_fast_path_agrees` checks it against
    `wolfe_base` on the base polytope itself.
    """
    k = len(l)
    tau = [True] * k if tau is None else list(tau)
    v0 = list(start) if start is not None else [u[j] for j in range(k)]
    corral, coeff, point = [v0], [F(1)], list(v0)
    cycles = 0
    while True:
        v = [l[j] if point[j] > 0 else (u[j] if point[j] < 0 else
                                        (l[j] if tau[j] else u[j])) for j in range(k)]
        value = dot(point, point)
        if dot(v, point) >= value:
            return cycles
        if cycles >= cap or any(v == c for c in corral):
            return None
        pts, warm = corral + [v], coeff + [F(0)]
        while True:
            pr = _affine_min(pts)
            if pr is None:
                return None
            if all(x > 0 for x in pr):
                corral, coeff = pts, pr
                break
            bad = [i for i in range(len(pts)) if pr[i] <= 0]
            mv = [i for i in bad if warm[i] != pr[i]]
            th = min((warm[i] / (warm[i] - pr[i]) for i in mv), default=F(1))
            if any(warm[i] == pr[i] == 0 for i in bad):
                th = F(0)
            warm = [(1 - th) * a + th * b for a, b in zip(warm, pr)]
            zeros = [i for i in range(len(pts)) if warm[i] == 0]
            pts = [p for i, p in enumerate(pts) if i not in zeros]
            warm = [x for i, x in enumerate(warm) if i not in zeros]
        point = [sum((cc * p[j] for cc, p in zip(coeff, corral)), F(0)) for j in range(k)]
        assert dot(point, point) < value
        cycles += 1


def box_fast_path_agrees(ks, cs):
    """The fast path reproduces `wolfe_base` on the base polytope itself."""
    checked = 0
    for c in cs:
        for k in ks:
            n, f, A, Bv = family(k, c)
            l = [-F(c) ** j for j in range(1, k + 1)]
            u = [F(1)] * k
            for tau in product([0, 1], repeat=k):
                for sgn in product([0, 1], repeat=k):
                    st = []
                    for j in range(k):
                        st += [2 * j + 1, 2 * j] if sgn[j] else [2 * j, 2 * j + 1]
                    slow = wolfe_base(n, f, start=st, tie=tie_order(k, tau),
                                      max_cycles=8 * 2 ** k)
                    v0 = [l[j] if sgn[j] else u[j] for j in range(k)]
                    fast = wolfe_box_form(l, u, start=v0, tau=tau)
                    assert slow['terminated'] and slow['major_cycles'] == fast, (c, k, tau, sgn)
                    checked += 1
    return checked


def tau_scan_deep(k, c):
    l = [-F(c) ** j for j in range(1, k + 1)]
    u = [F(1)] * k
    vals = sorted(wolfe_box_form(l, u, tau=tau) for tau in product([0, 1], repeat=k))
    return {'k': k, 'tau_vectors': len(vals), 'min': vals[0], 'max': vals[-1],
            'mean': round(statistics.mean(vals), 2), 'median': statistics.median(vals)}


def start_scan_deep(k, c):
    l = [-F(c) ** j for j in range(1, k + 1)]
    u = [F(1)] * k
    vals = [wolfe_box_form(l, u, start=[l[j] if s[j] else u[j] for j in range(k)])
            for s in product([0, 1], repeat=k)]
    return {'k': k, 'starts': len(vals), 'min': min(vals), 'max': max(vals)}


def audit(max_k=8, tau_k=7, start_k=7, c_list=(3, 4), deep_tau=8, deep_start=9):
    result = {
        'scope': 'exact rational audit of the base-polytope theorem; '
                 'search maxima elsewhere in the repository are not part of this file',
        'reduction_lemma_random_checks': check_reduction(40, seed=11),
        'main_counts': main_counts(max_k, list(c_list)),
        'all_start_vertices_c4': start_scan(start_k, 4),
        'all_tie_vectors_c4': tau_scan(tau_k, 4),
        'coupled_variant_c4': coupled_variant(5, 4, 20),
        'telescoping_repair': telescoping_repair(range(3, 11), [3, 4, 5, 7]),
        'box_fast_path_agreements': box_fast_path_agrees(range(2, 5), [3, 4]),
        'all_tie_vectors_c4_deep': [tau_scan_deep(k, 4) for k in range(4, deep_tau + 1)],
        'all_start_vertices_c3_deep': [start_scan_deep(k, 3) for k in range(2, deep_start + 1)],
    }
    return result


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--max-k', type=int, default=8)
    ap.add_argument('--tau-k', type=int, default=7)
    ap.add_argument('--start-k', type=int, default=7)
    ap.add_argument('--deep-tau', type=int, default=8,
                    help='largest k for the tie-vector scan run through the '
                         'validated box fast path (8 reproduces the manuscript table)')
    ap.add_argument('--deep-start', type=int, default=9,
                    help='largest k for the starting-vertex scan run through the '
                         'validated box fast path (9 reproduces the manuscript list)')
    args = ap.parse_args()
    print(json.dumps(audit(args.max_k, args.tau_k, args.start_k,
                           deep_tau=args.deep_tau, deep_start=args.deep_start),
                     indent=2))

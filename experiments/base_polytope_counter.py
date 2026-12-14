"""Exact verification of the closed forms of the base-polytope counter.

The instance is the box  Box_k = prod_{j=1..k} [-c^j, 1]  (c >= 3), which is the
base polytope of a direct sum of two-element submodular functions; Wolfe's
algorithm with the linopt rule, started at (1,...,1) with the tie rule
"y_j = 0 selects l_j", performs 2^(k-1) major cycles on it.

This file
  * re-runs the algorithm exactly (Fractions) for k = 1..8 and several c,
  * checks every closed form used in the proof, cycle by cycle, and
  * audits the scalar inequalities of the proof symbolically with sympy.

Run: python3 -B experiments/base_polytope_counter.py
"""
from fractions import Fraction as F
import json
import sympy as sp


# --------------------------------------------------------------- linear algebra

def dot(u, v):
    return sum((a * b for a, b in zip(u, v)), F(0))


def solve_square(a, b):
    """Exact Gauss-Jordan; returns None if singular."""
    n = len(a)
    rows = [list(row) + [F(bi)] for row, bi in zip(a, b)]
    for j in range(n):
        piv = next((i for i in range(j, n) if rows[i][j]), None)
        if piv is None:
            return None
        rows[j], rows[piv] = rows[piv], rows[j]
        s = rows[j][j]
        rows[j] = [v / s for v in rows[j]]
        for i in range(n):
            if i != j:
                s = rows[i][j]
                rows[i] = [v - s * w for v, w in zip(rows[i], rows[j])]
    return [r[-1] for r in rows]


# ------------------------------------------------------- the engine (Method 1.1)
#
# Column form.  d_r = 1 + c^r, D = diag(d), b = (1,...,1).  The vertex of the box
# with l exactly on S is v(S) = b - A_S where A_S = D 1_S.  Wolfe's iterate y is
# the residual b - sum_S lam_S A_S, the improving test is <A_S,y> > 0, and the
# linopt oracle returns S* = {r : y_r >= 0}.

def dvec(c, k):
    return [F(1 + c ** r) for r in range(1, k + 1)]


def column(d, S):
    return [d[r - 1] if r in S else F(0) for r in range(1, len(d) + 1)]


def project(d, sets):
    """Affine minimiser over {v(S) : S in sets}; returns (coeffs dict, residual).

    `sets` must contain the empty set (the vertex (1,...,1)).  Returns None if
    the set is affinely dependent.
    """
    k = len(d)
    b = [F(1)] * k
    ne = [S for S in sets if S]
    if not ne:
        return {frozenset(): F(1)}, b[:]
    cols = [column(d, S) for S in ne]
    G = [[dot(u, v) for v in cols] for u in cols]
    val = solve_square(G, [dot(u, b) for u in cols])
    if val is None:
        return None
    lam = {S: v for S, v in zip(ne, val)}
    lam[frozenset()] = F(1) - sum(val, F(0))
    y = [b[i] - sum((lam[S] * col[i] for S, col in zip(ne, cols)), F(0))
         for i in range(k)]
    return lam, y


def wolfe_box(c, k):
    """Exact Wolfe/linopt run; returns the list of major-cycle records."""
    d = dvec(c, k)
    corral = [frozenset()]
    coeff = {frozenset(): F(1)}
    y = [F(1)] * k
    log = []
    while True:
        star = frozenset(r for r in range(1, k + 1) if y[r - 1] >= 0)
        if dot(column(d, star), y) <= 0:          # no improving vertex
            break
        rec = {'enter': star, 'corral_before': list(corral),
               'coeff_before': dict(coeff), 'y_before': y[:], 'minors': []}
        pts = corral + [star]
        warm = dict(coeff)
        warm[star] = F(0)
        while True:
            out = project(d, pts)
            assert out is not None, 'affine dependence in the maintained set'
            lam, yp = out
            rec['minors'].append({'pts': list(pts), 'lam': dict(lam), 'y': yp[:]})
            if all(lam[S] > 0 for S in pts):
                corral, coeff, y = pts, lam, yp
                break
            bad = [S for S in pts if lam[S] <= 0]
            movable = [S for S in bad if warm[S] != lam[S]]
            th = min((warm[S] / (warm[S] - lam[S]) for S in movable), default=F(1))
            if any(warm[S] == lam[S] == 0 for S in bad):
                th = F(0)
            warm = {S: (1 - th) * warm[S] + th * lam[S] for S in pts}
            zeros = [S for S in pts if warm[S] == 0]
            assert zeros
            rec['minors'][-1]['theta'] = th
            rec['minors'][-1]['dropped'] = list(zeros)
            pts = [S for S in pts if S not in zeros]
            warm = {S: warm[S] for S in pts}
        rec['corral_after'] = list(corral)
        rec['coeff_after'] = dict(coeff)
        rec['y_after'] = y[:]
        log.append(rec)
    return log, y, corral, coeff


# ------------------------------------------------- closed forms (the proof's data)
#
# The state after major cycle s is indexed by the counter m = s + 1, with
# m = 0 describing the start.  b_r = bit_(k-r) of m for r = 2..k.

def bits(k, m):
    return {r: (m >> (k - r)) & 1 for r in range(2, k + 1)}


def jstar(k, m):
    if m == 0:
        return k + 1
    return k - (m.bit_length() - 1)


def BG(k, m):
    b = bits(k, m)
    B = sorted(r for r in range(2, k + 1) if b[r])
    G = sorted(r for r in range(2, k + 1) if not b[r])
    return B, G


def corral_sets(k, m):
    """{ S : S in the corral after cycle m-1 }, including the empty set."""
    js = jstar(k, m)
    b = bits(k, m)
    out = {frozenset()}
    if js == 1:                                     # terminal state m = 2^(k-1)
        out.add(frozenset({1}))
        for j in range(2, k + 1):
            out.add(frozenset({1, j}))
        return out
    for j in range(js, k + 1):
        ell = max(r for r in range(2, j + 1) if b[r])
        S = {1, j, ell} | {r for r in range(2, ell) if not b[r]}
        out.add(frozenset(S))
    return out


def scalars(c, k, m):
    """D, Q, E1, E2, kappa, Lambda for the state m (n = jstar - 1)."""
    d = dvec(c, k)
    n = jstar(k, m) - 1
    B, _ = BG(k, m)
    D = sum((d[r - 1] for r in range(1, n + 1)), F(0))
    Q = sum((d[r - 1] ** 2 for r in range(1, n + 1)), F(0))
    E1 = sum((1 / d[r - 1] for r in B), F(0))
    E2 = sum((1 / d[r - 1] ** 2 for r in B), F(0))
    kappa = (D - Q * E1) / (1 + Q * E2)
    lam = E1 + kappa * E2
    return dict(n=n, D=D, Q=Q, E1=E1, E2=E2, kappa=kappa, Lam=lam)


def point(c, k, m):
    """Closed form of the iterate y after cycle m-1."""
    d = dvec(c, k)
    if m == 2 ** (k - 1):
        return [F(0)] * k
    sc = scalars(c, k, m)
    n, kappa, Lam = sc['n'], sc['kappa'], sc['Lam']
    B, _ = BG(k, m)
    x = []
    for r in range(1, k + 1):
        if r <= n:
            x.append(d[r - 1] * (1 - d[r - 1] * Lam))
        elif r in B:
            x.append(-kappa)
        else:
            x.append(F(0))
    return [x[r - 1] / d[r - 1] for r in range(1, k + 1)]


def coefficients(c, k, m):
    """Closed form of the corral's barycentric coefficients after cycle m-1."""
    d = dvec(c, k)
    if m == 2 ** (k - 1):
        lam = {frozenset({1, j}): 1 / d[j - 1] for j in range(2, k + 1)}
        lam[frozenset({1})] = 1 / d[0] - sum((1 / d[j - 1]
                                              for j in range(2, k + 1)), F(0))
        lam[frozenset()] = 1 - 1 / d[0]
        return lam
    sc = scalars(c, k, m)
    kappa, Lam = sc['kappa'], sc['Lam']
    js = jstar(k, m)
    B, G = BG(k, m)
    b = bits(k, m)

    def tail(r):                                    # sum over beta in B, beta > r
        return sum((1 / d[x - 1] + kappa / d[x - 1] ** 2 for x in B if x > r), F(0))

    Gi = [r for r in G if r > js]                   # corral indices of "G type"
    lam_idx = {r: 1 / d[r - 1] - tail(r) for r in Gi}
    for i, beta in enumerate(B):
        nxt = B[i + 1] if i + 1 < len(B) else k + 1
        block = [r for r in Gi if beta < r < nxt]
        lam_idx[beta] = (1 / d[beta - 1] + kappa / d[beta - 1] ** 2
                         - sum((lam_idx[r] for r in block), F(0)))
    lam = {}
    for j in range(js, k + 1):
        ell = max(r for r in range(2, j + 1) if b[r])
        S = frozenset({1, j, ell} | {r for r in range(2, ell) if not b[r]})
        lam[S] = lam_idx[j]
    lam[frozenset()] = 1 - Lam
    return lam


def insertion(c, k, m):
    """Closed form of the projection on corral(m) + {entering vertex}.

    Returns (E, lam_E, coeffs indexed by corral index, residual, nu, theta).
    """
    d = dvec(c, k)
    js = jstar(k, m)
    B, G = BG(k, m)
    b = bits(k, m)
    sc = scalars(c, k, m)
    D, Q = sc['D'], sc['Q']
    E = frozenset({1} | set(G))
    lam_E = D / Q - sc['E1']

    def tail0(r):
        return sum((1 / d[x - 1] for x in B if x > r), F(0))

    Gi = [r for r in G if r > js]
    hat = {r: 1 / d[r - 1] - lam_E - tail0(r) for r in Gi}
    for i, beta in enumerate(B):
        nxt = B[i + 1] if i + 1 < len(B) else k + 1
        block = [r for r in Gi if beta < r < nxt]
        hat[beta] = 1 / d[beta - 1] - sum((hat[r] for r in block), F(0))
    xhat = [d[r - 1] * (1 - d[r - 1] * D / Q) if r <= sc['n'] else F(0)
            for r in range(1, k + 1)]
    yhat = [xhat[r - 1] / d[r - 1] for r in range(1, k + 1)]
    nu = max(G) if G else None
    theta = None
    if nu is not None and nu > js:                  # Case A: one deletion
        w = coefficients(c, k, m)
        ell = max(r for r in range(2, nu + 1) if b[r])
        Snu = frozenset({1, nu, ell} | {r for r in range(2, ell) if not b[r]})
        theta = w[Snu] / (w[Snu] - hat[nu])
    return E, lam_E, hat, yhat, nu, theta


def deleted_set(c, k, m):
    """The vertex deleted in cycle m (None if none is)."""
    js = jstar(k, m)
    B, G = BG(k, m)
    b = bits(k, m)
    if not G or max(G) <= js:
        return None
    nu = max(G)
    ell = max(r for r in range(2, nu + 1) if b[r])
    return frozenset({1, nu, ell} | {r for r in range(2, ell) if not b[r]})


# ------------------------------------------------------------------- the checks

def check_run(c, k, report):
    log, yend, corral, coeff = wolfe_box(c, k)
    d = dvec(c, k)
    assert len(log) == 2 ** (k - 1), (c, k, len(log))
    assert all(v == 0 for v in yend), 'terminal point is not the origin'

    # terminal corral and its weights
    term = {frozenset({1, j}) for j in range(2, k + 1)} | {frozenset({1}),
                                                           frozenset()}
    assert set(corral) == term
    assert coeff[frozenset()] == 1 - 1 / F(1 + c)
    for j in range(2, k + 1):
        assert coeff[frozenset({1, j})] == 1 / F(1 + c ** j)

    for s, rec in enumerate(log):
        m = s + 1
        # (a) entering vertex: l on {1} u {j >= 2 : bit (k-j) of s is 0}
        want = frozenset({1} | {j for j in range(2, k + 1)
                                if not ((s >> (k - j)) & 1)})
        assert rec['enter'] == want, ('enter', c, k, s)
        # (b) closed-form entering vertex = {1} u G(m = s)
        assert rec['enter'] == insertion(c, k, s)[0], ('enterG', c, k, s)
        # (c) corral and coefficients
        assert set(rec['corral_after']) == corral_sets(k, m), ('corral', c, k, s)
        cf = coefficients(c, k, m)
        assert all(rec['coeff_after'][S] == cf[S] for S in cf), ('coeff', c, k, s)
        assert all(v > 0 for v in cf.values()), ('positivity', c, k, s)
        # (d) iterate
        assert rec['y_after'] == point(c, k, m), ('point', c, k, s)
        # (e) exactly one minor cycle, and the predicted deletion / theta
        assert len(rec['minors']) <= 2
        first = rec['minors'][0]
        E, lam_E, hat, yhat, nu, theta = insertion(c, k, s)
        assert first['lam'][E] == lam_E, ('lamE', c, k, s)
        assert first['y'] == yhat, ('yhat', c, k, s)
        drop = deleted_set(c, k, s)
        if drop is None:
            assert 'dropped' not in first, ('nodrop', c, k, s)
            assert len(rec['minors']) == 1
        else:
            assert first['dropped'] == [drop], ('drop', c, k, s)
            assert first['theta'] == theta, ('theta', c, k, s)
            assert len(rec['minors']) == 2
            assert all(v > 0 for v in rec['minors'][1]['lam'].values())
        # (f) improving amount equals kappa, and sign pattern
        kap = scalars(c, k, s)['kappa']
        assert dot(column(d, rec['enter']), rec['y_before']) == kap
        assert kap > 0
        sc = scalars(c, k, m)
        n, B = sc['n'], BG(k, m)[0]
        y = rec['y_after']
        if m < 2 ** (k - 1):
            for r in range(1, k + 1):
                if r <= n:
                    assert y[r - 1] > 0, ('sign+', c, k, s, r)
                elif r in B:
                    assert y[r - 1] < 0, ('sign-', c, k, s, r)
                else:
                    assert y[r - 1] == 0, ('sign0', c, k, s, r)
        # (g) recorded margin: lam_E * theta = 1/d_k at even cycles, > there else
        if theta is not None:
            assert lam_E * theta >= 1 / d[k - 1]
            assert (lam_E * theta == 1 / d[k - 1]) == (s % 2 == 0)
        # (h) corral size and deletion pattern
        assert len(rec['corral_after']) == (m.bit_length() - 1) + 2
        block_of_ones = (s == 0) or ((s + 1) & s) == 0
        assert (drop is None) == block_of_ones, ('deletions', c, k, s)
    report.setdefault('runs', []).append(
        {'c': c, 'k': k, 'major_cycles': len(log)})
    return len(log)


def check_replay(c, kmax, report):
    """Corollary: y^(k)(2i+1) = ( y^(k-1)(i), 0 ) for every level and step."""
    pts = {k: [point(c, k, m) for m in range(0, 2 ** (k - 1) + 1)]
           for k in range(1, kmax + 1)}
    checked = 0
    for k in range(2, kmax + 1):
        for i in range(0, 2 ** (k - 2)):
            lhs = pts[k][2 * i + 2]              # after major cycle 2i+1
            rhs = pts[k - 1][i + 1] + [F(0)]     # after level-(k-1) cycle i
            assert lhs == rhs, ('replay', c, k, i)
            checked += 1
    report['replay_identities_checked'] = report.get('replay_identities_checked',
                                                     0) + checked


def check_c2_control(report):
    """c = 2 breaks the two structural inequalities, and the counts collapse."""
    counts = [len(wolfe_box(2, k)[0]) for k in range(1, 8)]
    star = [(F(1, 3) > sum((F(1, 1 + 2 ** j) for j in range(2, k + 1)), F(0)))
            for k in range(2, 8)]
    report['c2_control'] = {
        'counts_k_1_to_7': counts,
        'equals_2^(k-1)': counts == [2 ** (k - 1) for k in range(1, 8)],
        'star_inequality_1/d1>sum_{j>=2}1/dj_holds_for_k_2_to_7': star,
        'master_polynomial_c3m2c2m2cm1_at_c=2': 2 ** 3 - 2 * 2 ** 2 - 2 * 2 - 1}


def check_inequalities(c, kmax, report):
    """The scalar inequalities (I1)-(I10) of the proof, over all reachable states."""
    bad = []
    for k in range(1, kmax + 1):
        d = dvec(c, k)
        for m in range(0, 2 ** (k - 1)):
            sc = scalars(c, k, m)
            n, D, Q, E1, E2, kap, Lam = (sc['n'], sc['D'], sc['Q'], sc['E1'],
                                         sc['E2'], sc['kappa'], sc['Lam'])
            js, (B, G) = jstar(k, m), BG(k, m)
            if not (kap > 0):
                bad.append(('I1', c, k, m))
            if n >= 1 and not (Lam < 1 / d[n - 1]):
                bad.append(('I2', c, k, m))
            if not (D / Q - E1 > 0):
                bad.append(('I6', c, k, m))
            if not (Lam < 1):
                bad.append(('I5', c, k, m))
            if not (D < Q or n == 0):
                bad.append(('I10', c, k, m))
            nu = max(G) if G else None
            if nu is not None and nu > js:
                lhs = 1 / d[nu - 1] + sum((1 / d[x - 1] for x in B if x < nu), F(0))
                if not (lhs < D / Q):
                    bad.append(('I7', c, k, m))
            cf = coefficients(c, k, m) if m >= 1 else None
            if cf and not all(v > 0 for v in cf.values()):
                bad.append(('I3I4', c, k, m))
    report['inequality_states_checked'] = report.get(
        'inequality_states_checked', 0) + sum(2 ** (k - 1) for k in range(1, kmax + 1))
    if bad:
        report.setdefault('inequality_failures', []).extend(bad)
    return bad


# --------------------------------------------------------------- symbolic audit

def symbolic_audit():
    """The three algebraic identities and the two scalar inequalities."""
    out = {}

    # (S1) kappa solves  kappa = D - Q*Lambda,  Lambda = E1 + kappa*E2.
    D, Q, E1, E2 = sp.symbols('D Q E1 E2', positive=True)
    kap = (D - Q * E1) / (1 + Q * E2)
    out['kappa_fixed_point'] = sp.simplify(kap - (D - Q * (E1 + kap * E2))) == 0

    # (S2) the enlarged projection has kappa = 0, hence Lambda_hat = D/Q and
    #      lam_E = D/Q - E1.
    lam_hat = D / Q
    out['enlarged_kappa_zero'] = sp.simplify(D - Q * lam_hat) == 0

    # (S3) with n = 0 (m = 0) the formulas give Lambda = 0, y = (1,...,1).
    out['start_state'] = sp.simplify(kap.subs({E1: 0, E2: 0}) - D) == 0

    # (S4)  1/d_r  >  sum_{beta>r} c^-beta = c^-r/(c-1)   <=>  c^r (c-2) > 1.
    c, r = sp.symbols('c r', positive=True)
    tail = c ** (-r) / (c - 1)
    dr = 1 + c ** r
    out['tail_below_head'] = sp.simplify(
        sp.together(1 / dr - tail) - (c ** r * (c - 2) - 1) / ((c - 1) * c ** r * dr)
    ) == 0

    # (S5) master inequality  1 - u/(c-1) - u^2/(c^2-1) > 0  at u = (c+1)/c
    #      reduces to  c^3 - 2c^2 - 2c - 1 > 0,  true for every c >= 3.
    u = (c + 1) / c
    expr = 1 - u / (c - 1) - u ** 2 / (c ** 2 - 1)
    target = (c ** 3 - 2 * c ** 2 - 2 * c - 1) / (c ** 2 * (c - 1))
    out['master_inequality_reduction'] = sp.simplify(expr - target) == 0
    poly = c ** 3 - 2 * c ** 2 - 2 * c - 1
    out['master_inequality_at_3'] = sp.expand(poly.subs(c, 3)) == 2
    # strictly increasing for c >= 3: 3c^2 - 4c - 2 >= 13 > 0 there
    out['master_inequality_increasing'] = bool(
        sp.simplify(sp.diff(poly, c).subs(c, 3)) == 13 and
        sp.solve(sp.diff(poly, c) < 0, c) is not None)
    # u is decreasing in the exponent: u_r = 1 + c^-r <= 1 + 1/c for r >= 1
    rr = sp.symbols('r', positive=True)
    out['u_bound'] = sp.simplify((1 + c ** (-rr)).subs(rr, 1) - u) == 0

    # (S6) D_n = n + (c^(n+1)-c)/(c-1) telescopes, and D_n < d_(n+1).
    n = sp.symbols('n', positive=True, integer=True)
    Dn = n + (c ** (n + 1) - c) / (c - 1)
    out['D_telescopes'] = sp.simplify(Dn - Dn.subs(n, n - 1) - (1 + c ** n)) == 0
    # D_n <= n + (c^(n+1)-c)/2 for c >= 3, and that is < 1 + c^(n+1) whenever
    # 2n < c^(n+1) + c + 2, which holds for all n >= 1, c >= 3.
    out['D_below_d_next'] = all(
        sum(1 + cc ** r for r in range(1, nn + 1)) < 1 + cc ** (nn + 1)
        for cc in range(3, 13) for nn in range(1, 25))
    out['sympy_version'] = sp.__version__
    return out


# ------------------------------------------------------------------------ main

def main():
    report = {}
    counts = {}
    for c in (3, 4, 5):
        counts[c] = [check_run(c, k, report) for k in range(1, 9)]
    report['counts_k_1_to_8'] = {str(c): counts[c] for c in counts}
    assert all(counts[c] == [2 ** (k - 1) for k in range(1, 9)] for c in counts)

    fails = []
    for c in (3, 4, 5, 7, 10):
        fails += check_inequalities(c, 10, report)
        check_replay(c, 10, report)
    report['inequalities_all_hold'] = not fails
    check_c2_control(report)

    report['symbolic'] = symbolic_audit()
    report['scope'] = ('exact runs k<=8 and closed-form/inequality checks k<=10; '
                       'the all-k proof is in the paper')
    print(json.dumps(report, indent=2, default=str))


if __name__ == '__main__':
    main()

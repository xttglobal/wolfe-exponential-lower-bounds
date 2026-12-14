"""Exact rational Wolfe minimum-norm-point algorithm on a submodular base polytope.

This is the Fujishige-Wolfe setting: the linear-optimization (linopt) insertion
rule over B(f) is Edmonds' greedy algorithm.  The engine below never enumerates
vertices; it calls the greedy oracle, exactly as the deployed algorithm does.

Conventions match Method 1.1 of De Loera-Haddock-Rademacher (SIAM J. Comput. 49
(2020) 138-169): a major cycle inserts one improving vertex and then performs
affine projections with ratio deletions until the maintained set is a corral.

Run: python3 -B experiments/base_polytope_wolfe.py
"""
from fractions import Fraction as F
from itertools import combinations
import sys

from dual_certificates import dot, solve_square


# ---------------------------------------------------------------- submodularity

def submodular_violations(n, f, limit=None):
    """Return violating pairs of f(S)+f(T) >= f(S|T)+f(S&T).  Exponential; small n."""
    ground = range(n)
    subsets = [frozenset(c) for r in range(n + 1) for c in combinations(ground, r)]
    bad = []
    for s in subsets:
        for t in subsets:
            if f(s) + f(t) < f(s | t) + f(s & t):
                bad.append((sorted(s), sorted(t)))
                if limit and len(bad) >= limit:
                    return bad
    return bad


def local_submodular_violations(n, f):
    """Diminishing returns form: f(S+i)-f(S) >= f(T+i)-f(T) for S subset T, i not in T.

    Equivalent to submodularity and cheaper: only pairs S = T - j are needed.
    """
    ground = list(range(n))
    bad = []
    for r in range(n - 1):
        for c in combinations(ground, r):
            s = frozenset(c)
            rest = [x for x in ground if x not in s]
            for i, j in combinations(rest, 2):
                if f(s | {i}) - f(s) < f(s | {i, j}) - f(s | {j}):
                    bad.append((sorted(s), i, j))
    return bad


# ------------------------------------------------------------------- oracles

def greedy(n, f, y, tie=None):
    """Vertex of B(f) minimising <v,y>.

    Edmonds' greedy on the increasing order of y.  `tie` is a permutation of the
    ground set giving the deterministic order used inside blocks of equal y.
    """
    order = sorted(range(n), key=lambda i: (y[i], (tie or list(range(n))).index(i)))
    v = [F(0)] * n
    prefix, value = frozenset(), F(0)
    for i in order:
        nxt = prefix | {i}
        new = f(nxt)
        v[i] = new - value
        prefix, value = nxt, new
    return v


def vertex_of_order(n, f, order):
    v = [F(0)] * n
    prefix, value = frozenset(), F(0)
    for i in order:
        nxt = prefix | {i}
        new = f(nxt)
        v[i] = new - value
        prefix, value = nxt, new
    return v


def all_vertices(n, f):
    """Every greedy point, deduplicated.  Exponential; for cross-checks only."""
    from itertools import permutations
    seen = {}
    for order in permutations(range(n)):
        v = tuple(vertex_of_order(n, f, order))
        seen.setdefault(v, order)
    return [list(v) for v in seen]


# --------------------------------------------------------------------- Wolfe

def affine_minimum(points):
    """Barycentric coefficients of the minimum-norm point of aff(points)."""
    anchor, rest = points[0], points[1:]
    if not rest:
        return [F(1)]
    diffs = [[a - b for a, b in zip(p, anchor)] for p in rest]
    block = [[dot(d, e) for e in diffs] for d in diffs]
    rhs = [-dot(d, anchor) for d in diffs]
    values = solve_square(block, rhs)
    if values is None:
        return None
    return [F(1) - sum(values, F(0))] + list(values)


def wolfe_base(n, f, start=None, tie=None, deletion='all', max_cycles=20000,
               record=False, check_optimal=True):
    """Wolfe's algorithm with the linopt (greedy) insertion rule on B(f).

    start: an ordering of the ground set giving the initial greedy vertex
           (default: the identity ordering).
    """
    tie = list(tie or range(n))
    corral = [vertex_of_order(n, f, list(start or range(n)))]
    coeff = [F(1)]
    point = corral[0][:]
    cycles = minor = zero_steps = 0
    trace = []
    while True:
        v = greedy(n, f, point, tie)
        value = dot(point, point)
        if dot(v, point) >= value:
            break
        if cycles >= max_cycles:
            return {'major_cycles': cycles, 'terminated': False, 'point': point,
                    'corral': corral, 'trace': trace}
        entering = v
        assert all(entering != c for c in corral), 'improving vertex already in corral'
        pts = corral + [entering]
        warm = coeff + [F(0)]
        events = []
        while True:
            projected = affine_minimum(pts)
            assert projected is not None, 'affine dependence in maintained set'
            if all(x > 0 for x in projected):
                corral, coeff = pts, projected
                break
            bad = [i for i in range(len(pts)) if projected[i] <= 0]
            movable = [i for i in bad if warm[i] != projected[i]]
            theta = min((warm[i] / (warm[i] - projected[i]) for i in movable), default=F(1))
            if any(warm[i] == projected[i] == 0 for i in bad):
                theta = F(0)
            assert 0 <= theta <= 1
            warm = [(1 - t) * x + t * y for x, y, t in zip(warm, projected, [theta] * len(warm))]
            assert min(warm) >= 0 and sum(warm) == F(1)
            zeros = [i for i in range(len(pts)) if warm[i] == 0]
            assert zeros
            drop = zeros if deletion == 'all' else [zeros[0] if deletion == 'first' else zeros[-1]]
            pts = [p for i, p in enumerate(pts) if i not in drop]
            warm = [x for i, x in enumerate(warm) if i not in drop]
            minor += 1
            zero_steps += theta == 0
            events.append({'dropped': len(drop), 'theta': theta})
            assert len(events) <= n + 2
        new_point = [sum((c * p[j] for c, p in zip(coeff, corral)), F(0)) for j in range(n)]
        assert dot(new_point, new_point) < value, 'norm must strictly decrease'
        point = new_point
        cycles += 1
        if record:
            trace.append({'entering': entering[:], 'corral': [p[:] for p in corral],
                          'coefficients': coeff[:], 'squared_norm': dot(point, point),
                          'minor_events': events})
    out = {'major_cycles': cycles, 'minor_cycles': minor, 'zero_minor_steps': zero_steps,
           'terminated': True, 'point': point, 'squared_norm': dot(point, point),
           'corral': corral, 'coefficients': coeff, 'trace': trace}
    if check_optimal:
        # optimality over B(f): <v,point> >= ||point||^2 for the greedy minimiser
        assert dot(greedy(n, f, point, tie), point) >= dot(point, point)
    return out


# --------------------------------------------------- submodular function builders

def coverage(n, sets, weights, shift=None):
    """f(S) = sum_t w_t [S & S_t nonempty] - sum_{i in S} c_i.  Submodular."""
    sets = [frozenset(s) for s in sets]
    shift = shift or [F(0)] * n

    def f(S):
        S = frozenset(S)
        total = sum((w for s, w in zip(sets, weights) if s & S), F(0))
        return total - sum((shift[i] for i in S), F(0))
    return f


def concave_blocks(n, sets, gs, shift=None):
    """f(S) = sum_t g_t(|S & S_t|) - modular shift, with g_t concave, g_t(0)=0."""
    sets = [frozenset(s) for s in sets]
    shift = shift or [F(0)] * n

    def f(S):
        S = frozenset(S)
        total = sum((g[len(s & S)] for s, g in zip(sets, gs)), F(0))
        return total - sum((shift[i] for i in S), F(0))
    return f


def tabulated(n, table):
    """f from an explicit dict frozenset -> Fraction."""
    def f(S):
        return table[frozenset(S)]
    return f


if __name__ == '__main__':
    # Self-test: a small coverage polytope, cross-checked against explicit vertices.
    n = 4
    f = coverage(n, [(0, 1), (1, 2), (2, 3), (0, 3)], [F(3), F(5), F(7), F(11)],
                 shift=[F(4), F(4), F(4), F(4)])
    assert not local_submodular_violations(n, f)
    assert not submodular_violations(n, f, limit=1)
    res = wolfe_base(n, f, record=True)
    verts = all_vertices(n, f)
    # brute-force minimum norm over the polytope via all vertex subsets is skipped;
    # instead verify the returned point is optimal against every vertex.
    assert all(dot(v, res['point']) >= res['squared_norm'] for v in verts)
    print('vertices', len(verts), 'major cycles', res['major_cycles'],
          'squared norm', res['squared_norm'])

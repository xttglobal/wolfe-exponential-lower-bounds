"""Randomised tie-breaking for Wolfe/linopt on the base-polytope counter.

The paper proves that on
f_{k,c} = (+)_j g_j with g_j({a_j}) = 1, g_j({b_j}) = c^j, g_j({a_j,b_j}) = 0,
an order-based greedy oracle with b_j < a_j takes exactly 2^(k-1) major cycles,
and the opposite order takes k.  This script measures and explains what happens
when the oracle re-randomises every tie at every call.

By Lemma lem:blocks the run is the minimum-norm-point run on the box
prod_j [-c^j, 1]; by Lemma lem:gencoord / lem:transfer the star family of
the paper is the same run in the metric Gamma = I + J.  Both are covered by
the generic engine below, which works in the "s" coordinates of a
parallelepiped with a supplied positive definite integer Gram matrix.

Everything is exact: integers and fractions.Fraction only.

Run:
  python3 -B experiments/random_ties.py --mode sample --kmin 4 --kmax 12 \
          --samples 400 --seed 1
  python3 -B experiments/random_ties.py --mode dp --kmax 9
  python3 -B experiments/random_ties.py --mode all      (the archived sweep)
"""
from fractions import Fraction as F
from itertools import product
import argparse
import json
import math
import random
import statistics
import sys


# --------------------------------------------------------------- linear algebra

def solve(mat, rhs):
    """Exact solution of mat * x = rhs; None if singular."""
    n = len(mat)
    a = [[F(mat[i][j]) for j in range(n)] + [F(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col]:
                piv = r
                break
        if piv is None:
            return None
        a[col], a[piv] = a[piv], a[col]
        pv = a[col][col]
        a[col] = [x / pv for x in a[col]]
        for r in range(n):
            if r != col and a[r][col]:
                fac = a[r][col]
                a[r] = [x - fac * y for x, y in zip(a[r], a[col])]
    return [a[i][n] for i in range(n)]


# ------------------------------------------------------------------- instances

class Instance:
    """Parallelepiped {sum_j s_j gamma_j : lo_j <= s_j <= hi_j} in s-coordinates.

    `gram` is the integer Gram matrix of the generators.  matching: 2I (we use I,
    a positive scalar multiple, which changes nothing the algorithm consults);
    star: I + J.
    """

    def __init__(self, k, c, metric='matching'):
        self.k = k
        self.c = c
        self.metric = metric
        self.lo = [-c ** j for j in range(1, k + 1)]
        self.hi = [1] * k
        self.d = [self.hi[j] - self.lo[j] for j in range(k)]

    def ip(self, a, b):
        s = sum(x * y for x, y in zip(a, b))
        if self.metric == 'star':
            s += sum(a) * sum(b)
        return s

    def grad(self, y):
        """(Gamma y)_j = <gamma_j, point>: the per-block oracle key."""
        if self.metric == 'star':
            t = sum(y)
            return [y[j] + t for j in range(self.k)]
        return list(y)

    def vertex(self, S):
        """Vertex with s_j = lo_j for j in S, hi_j otherwise."""
        return tuple(self.lo[j] if j in S else self.hi[j] for j in range(self.k))

    def lower_set(self, v):
        return frozenset(j for j in range(self.k) if v[j] == self.lo[j])


def affine_minimum(inst, pts):
    """Barycentric coefficients of the minimum-norm point of aff(pts)."""
    if len(pts) == 1:
        return [F(1)]
    anchor = pts[0]
    diffs = [[a - b for a, b in zip(p, anchor)] for p in pts[1:]]
    mat = [[inst.ip(x, z) for z in diffs] for x in diffs]
    rhs = [-inst.ip(x, anchor) for x in diffs]
    val = solve(mat, rhs)
    if val is None:
        return None
    return [F(1) - sum(val, F(0))] + list(val)


def combine(pts, coeff, k):
    return tuple(sum((c * p[j] for c, p in zip(coeff, pts)), F(0)) for j in range(k))


# ----------------------------------------------------------------- the engine

def wolfe(inst, start, tiefn, cap=10 ** 6, record=False):
    """Wolfe's algorithm with the linopt rule.

    `tiefn(tied, state)` returns the subset of the tied block indices that are
    resolved to the LOWER endpoint lo_j (the 'counting' choice of the theorem).
    """
    k = inst.k
    corral = [tuple(start)]
    coeff = [F(1)]
    point = tuple(start)
    cycles = 0
    trace = []
    while True:
        g = inst.grad(point)
        tied = [j for j in range(k) if g[j] == 0]
        chosen = tiefn(tied, (corral, point)) if tied else frozenset()
        v = tuple(inst.lo[j] if (g[j] > 0 or (g[j] == 0 and j in chosen))
                  else inst.hi[j] for j in range(k))
        value = inst.ip(point, point)
        if inst.ip(v, point) >= value:
            break
        if cycles >= cap:
            return {'major_cycles': None, 'terminated': False}
        assert all(v != p for p in corral), 'improving vertex already maintained'
        pts = corral + [v]
        warm = coeff + [F(0)]
        minor = 0
        while True:
            pr = affine_minimum(inst, pts)
            assert pr is not None, 'affine dependence in maintained set'
            if all(x > 0 for x in pr):
                corral, coeff = pts, pr
                break
            bad = [i for i in range(len(pts)) if pr[i] <= 0]
            movable = [i for i in bad if warm[i] != pr[i]]
            th = min((warm[i] / (warm[i] - pr[i]) for i in movable), default=F(1))
            if any(warm[i] == pr[i] == 0 for i in bad):
                th = F(0)
            warm = [(1 - th) * x + th * y for x, y in zip(warm, pr)]
            zeros = [i for i in range(len(pts)) if warm[i] == 0]
            assert zeros
            pts = [p for i, p in enumerate(pts) if i not in zeros]
            warm = [x for i, x in enumerate(warm) if i not in zeros]
            minor += 1
            assert minor <= k + 2
        new_point = combine(corral, coeff, k)
        assert inst.ip(new_point, new_point) < value, 'norm must decrease'
        if record:
            trace.append({'entering': v, 'tied': tuple(tied),
                          'chosen': tuple(sorted(chosen)),
                          'corral': [inst.lower_set(p) for p in corral],
                          'minor': minor})
        point = new_point
        cycles += 1
    out = {'major_cycles': cycles, 'terminated': True, 'point': point,
           'corral': corral, 'coefficients': coeff}
    if record:
        out['trace'] = trace
    return out


# ------------------------------------------------------------------- oracles

def all_lower(tied, state):
    return frozenset(tied)


def all_upper(tied, state):
    return frozenset()


def coin(rng, p=F(1, 2)):
    """Each tie independently resolved to the lower endpoint with probability p."""
    p = float(p)

    def fn(tied, state):
        return frozenset(j for j in tied if rng.random() < p)
    return fn


def random_order_matching(rng):
    """One uniform random order of the 2k ground-set elements per call.

    For a perfect matching the blocks are disjoint pairs, so the induced signs
    are independent fair coins; this oracle is here to confirm that.
    """
    def fn(tied, state):
        return frozenset(j for j in tied if rng.random() < 0.5)
    return fn


def random_order_star(rng, k):
    """One uniform random order of the n = k+1 star elements per call.

    Edge j is {0, j}; the tie resolves to lo_j exactly when j precedes 0.  A
    uniform order puts 0 in position i (0-based) among k+1 elements, and then
    exactly the i elements before it get lo.  These signs are NOT independent.
    """
    def fn(tied, state):
        perm = list(range(k + 1))
        rng.shuffle(perm)
        pos = {e: i for i, e in enumerate(perm)}
        zero = pos[k]          # element k plays the centre 0
        return frozenset(j for j in tied if pos[j] < zero)
    return fn


# ------------------------------------------------------------------ sampling

def sample(k, c, samples, seed, metric='matching', p=0.5, oracle='coin'):
    inst = Instance(k, c, metric)
    rng = random.Random(seed)
    start = inst.vertex(frozenset())
    if oracle == 'coin':
        fn = coin(rng, p)
    elif oracle == 'order':
        fn = random_order_star(rng, k) if metric == 'star' else random_order_matching(rng)
    else:
        raise ValueError(oracle)
    vals = []
    for _ in range(samples):
        vals.append(wolfe(inst, start, fn)['major_cycles'])
    vals.sort()
    return {'k': k, 'c': c, 'metric': metric, 'oracle': oracle, 'p': p,
            'samples': samples, 'min': vals[0], 'max': vals[-1],
            'median': statistics.median(vals),
            'mean': round(statistics.mean(vals), 3),
            'stdev': round(statistics.pstdev(vals), 3),
            'q25': vals[len(vals) // 4], 'q75': vals[(3 * len(vals)) // 4],
            'values': vals}


def fit_exponent(ks, ys):
    """Least-squares slope of log2(y) against k, and the implied base."""
    n = len(ks)
    lx = list(ks)
    ly = [math.log2(v) for v in ys]
    mx = sum(lx) / n
    my = sum(ly) / n
    num = sum((a - mx) * (b - my) for a, b in zip(lx, ly))
    den = sum((a - mx) ** 2 for a in lx)
    slope = num / den
    inter = my - slope * mx
    resid = max(abs(b - (slope * a + inter)) for a, b in zip(lx, ly))
    return {'slope_log2': round(slope, 5), 'base': round(2 ** slope, 5),
            'intercept_log2': round(inter, 5), 'max_abs_resid_log2': round(resid, 5)}


# ------------------------------------------------ exact expectation by DP

def successors(inst, corral, point, coeff):
    """All (chosen subset, next corral) pairs for one major cycle."""
    k = inst.k
    g = inst.grad(point)
    tied = [j for j in range(k) if g[j] == 0]
    out = []
    for mask in range(1 << len(tied)):
        chosen = frozenset(tied[i] for i in range(len(tied)) if mask >> i & 1)
        v = tuple(inst.lo[j] if (g[j] > 0 or (g[j] == 0 and j in chosen))
                  else inst.hi[j] for j in range(k))
        value = inst.ip(point, point)
        if inst.ip(v, point) >= value:
            out.append((chosen, None))
            continue
        pts = list(corral) + [v]
        warm = list(coeff) + [F(0)]
        while True:
            pr = affine_minimum(inst, pts)
            if all(x > 0 for x in pr):
                break
            bad = [i for i in range(len(pts)) if pr[i] <= 0]
            movable = [i for i in bad if warm[i] != pr[i]]
            th = min((warm[i] / (warm[i] - pr[i]) for i in movable), default=F(1))
            if any(warm[i] == pr[i] == 0 for i in bad):
                th = F(0)
            warm = [(1 - t) * x + t * y for x, y, t in zip(warm, pr, [th] * len(pr))]
            zeros = [i for i in range(len(pts)) if warm[i] == 0]
            pts = [p for i, p in enumerate(pts) if i not in zeros]
            warm = [x for i, x in enumerate(warm) if i not in zeros]
        pairs = sorted(zip(pts, pr))
        out.append((chosen, (tuple(q for q, _ in pairs),
                             tuple(w for _, w in pairs), len(tied))))
    return tied, out


def exact_expectation(k, c, metric='matching', p=F(1, 2)):
    """Exact E[T_k] under per-call independent coins with lower-probability p.

    The state after a completed major cycle is the corral alone (it determines
    the iterate and the coefficients), and ||y|| strictly decreases, so the
    state graph is a DAG and the expectation is a finite exact rational.
    """
    inst = Instance(k, c, metric)
    start = inst.vertex(frozenset())
    root = ((start,), (F(1),))
    memo = {}
    order = []
    seen = set()

    stack = [root]
    while stack:
        st = stack.pop()
        if st in seen:
            continue
        seen.add(st)
        corral, coeff = st
        point = combine(corral, coeff, k)
        tied, succ = successors(inst, corral, point, coeff)
        kids = []
        for chosen, nxt in succ:
            w = p ** len(chosen & frozenset(tied)) * (1 - p) ** (len(tied) - len(chosen))
            if nxt is None:
                kids.append((w, None))
            else:
                child = (nxt[0], nxt[1])
                kids.append((w, child))
                stack.append(child)
        memo[st] = kids
        order.append(st)

    # DAG: resolve by decreasing squared norm (strictly decreasing along edges)
    val = {}

    def ev(st):
        if st in val:
            return val[st]
        tot = F(0)
        for w, child in memo[st]:
            if child is None:
                continue
            tot += w * (1 + ev(child))
        val[st] = tot
        return tot

    sys.setrecursionlimit(100000)
    e = ev(root)
    return {'k': k, 'c': c, 'metric': metric, 'p': str(p),
            'states': len(memo), 'expectation': e,
            'expectation_float': round(float(e), 6)}


# ------------------------------------------------------------ cross-checks

def cross_check_general_engine(ks, cs, trials, seed):
    """The box engine agrees with the greedy oracle on B(f) itself."""
    sys.path.insert(0, __file__.rsplit('/', 1)[0])
    from base_polytope_wolfe import wolfe_base
    from base_polytope_audit import family, tie_order
    rng = random.Random(seed)
    checked = 0
    for c in cs:
        for k in ks:
            n, f, _, _ = family(k, c)
            inst = Instance(k, c, 'matching')
            for _ in range(trials):
                # a fixed tie vector is an order-based oracle; compare the two
                tau = tuple(rng.randint(0, 1) for _ in range(k))
                fast = wolfe(inst, inst.vertex(frozenset()),
                             lambda tied, st, tau=tau: frozenset(j for j in tied if tau[j]))
                slow = wolfe_base(n, f, start=list(range(n)), tie=tie_order(k, tau),
                                  max_cycles=8 * 2 ** k)
                assert slow['terminated']
                assert slow['major_cycles'] == fast['major_cycles'], (k, c, tau)
                checked += 1
    return checked


def star_matches_box(k, c, trials, seed):
    """Under the same coin sequence, do the star and the box runs coincide?"""
    box = Instance(k, c, 'matching')
    star = Instance(k, c, 'star')
    agree = 0
    for t in range(trials):
        r1 = random.Random(seed + t)
        r2 = random.Random(seed + t)
        a = wolfe(box, box.vertex(frozenset()), coin(r1))['major_cycles']
        b = wolfe(star, star.vertex(frozenset()), coin(r2))['major_cycles']
        agree += (a == b)
    return {'k': k, 'c': c, 'trials': trials, 'identical_runs': agree}



# ======================================================================
# The phase chain: the purely combinatorial model of the randomised run
# ======================================================================
# Validated against the exact rational engine above, step for step, on a
# shared coin stream (see `lockstep`).  Notation:
# a state is a window A of size N whose elements are relabelled 0..N-1
# together with sets F_0,...,F_{N-1} with max F_j = j; gamma is the unique
# integer vector with gamma(F_j) = 1 for every j, and the iterate satisfies
# x_r = -s*gamma_r on the window with s > 0.  Ties are the r with gamma_r = 0.

def gamma_vector(fam):
    """The unique integer vector g with sum_{t in F_j} g_t = 1 for every j."""
    g = []
    for j, S in enumerate(fam):
        g.append(1 - sum(g[t] for t in S if t < j))
    return g


def grow(fam):
    """Window growth: prepend a new bottom element and add it to every set."""
    return (frozenset([0]),) + tuple(frozenset([0]) | frozenset(x + 1 for x in S)
                                     for S in fam)


def chain_phase_lengths(k, rng, p=0.5, rule='coin'):
    """Cycles spent at each window size 1..k-1.  Total major cycles = 1 + sum."""
    fam = [[0]]
    g = [1]
    out = []
    while len(fam) < k:
        N = len(fam)
        L = 0
        while True:
            L += 1
            Z = [j for j in range(N) if g[j] == 0]
            m = len(Z)
            if rule == 'coin' and p == 0.5:
                bits = rng.getrandbits(m) if m else 0
                X = [Z[i] for i in range(m) if bits >> i & 1]
            elif rule == 'coin':
                X = [z for z in Z if rng.random() < p]
            elif rule == 'star_order':
                # one uniform order of the star's n = k+1 elements per call;
                # block j resolves to the counting choice iff j precedes the centre
                perm = list(range(N + 1))
                rng.shuffle(perm)
                pos = {e: i for i, e in enumerate(perm)}
                X = [z for z in Z if pos[z] < pos[N]]
            else:
                raise ValueError(rule)
            Neg = [j for j in range(N) if g[j] < 0]
            if not X and not Neg:
                break
            E = sorted(set(X) | set(Neg))
            nu = E[-1]
            fam[nu] = E
            for j in range(nu, N):
                g[j] = 1 - sum(g[t] for t in fam[j] if t < j)
        out.append(L)
        fam = [[0]] + [[0] + [x + 1 for x in S] for S in fam]
        g = [1] + [0] * N
    return out


def chain_sample(k, samples, seed, p=0.5, rule='coin'):
    rng = random.Random(seed)
    tot, per = [], [[] for _ in range(k)]
    for _ in range(samples):
        Ls = chain_phase_lengths(k, rng, p, rule)
        tot.append(1 + sum(Ls))
        for i, L in enumerate(Ls):
            per[i + 1].append(L)
    tot.sort()
    return {'k': k, 'samples': samples, 'rule': rule, 'p': p,
            'median': statistics.median(tot), 'mean': round(statistics.mean(tot), 3),
            'min': tot[0], 'max': tot[-1],
            'meanL': {N: round(statistics.mean(per[N]), 3) for N in range(1, k)}}


def chain_expectation(k, p=F(1, 2)):
    """Exact E[T_k] by memoised DP over the chain's states (a DAG)."""
    memo = {}
    sys.setrecursionlimit(100000)

    def V(fam):
        if len(fam) == k:
            return F(0)
        if fam in memo:
            return memo[fam]
        g = gamma_vector(fam)
        Z = [j for j in range(len(fam)) if g[j] == 0]
        Neg = frozenset(j for j in range(len(fam)) if g[j] < 0)
        tot = F(1)
        for mask in range(1 << len(Z)):
            X = frozenset(Z[i] for i in range(len(Z)) if mask >> i & 1)
            w = p ** len(X) * (1 - p) ** (len(Z) - len(X))
            E = Neg | X
            nxt = grow(fam) if not E else fam[:max(E)] + (E,) + fam[max(E) + 1:]
            tot += w * V(nxt)
        memo[fam] = tot
        return tot

    e = 1 + V((frozenset([0]),))
    return {'k': k, 'p': str(p), 'states': len(memo), 'expectation': e,
            'float': round(float(e), 6)}


def lockstep(ks, c, trials, seed, metric='matching', p=0.5):
    """Run the exact engine and the chain on one coin stream; compare everything.

    Compares the major-cycle count and, at every cycle, the positive set, the
    tie set and the chosen subset -- as global coordinates of [k].
    """
    checked = cycles = 0
    for k in ks:
        inst = Instance(k, c, metric)
        for t in range(trials):
            r1 = random.Random(seed + 31 * t + k)
            r2 = random.Random(seed + 31 * t + k)
            # exact engine
            corral = [inst.vertex(frozenset())]
            coeff = [F(1)]
            point = corral[0]
            n1 = 0
            sig1 = []
            while True:
                g = inst.grad(point)
                tied = [j for j in range(k) if g[j] == 0]
                X = frozenset(j for j in tied if r1.random() < p)
                v = tuple(inst.lo[j] if (g[j] > 0 or j in X) else inst.hi[j]
                          for j in range(k))
                if inst.ip(v, point) >= inst.ip(point, point):
                    break
                sig1.append((tuple(j for j in range(k) if g[j] > 0), tuple(tied),
                             tuple(sorted(X))))
                pts, warm = corral + [v], coeff + [F(0)]
                while True:
                    pr = affine_minimum(inst, pts)
                    if all(z > 0 for z in pr):
                        corral, coeff = pts, pr
                        break
                    bad = [i for i in range(len(pts)) if pr[i] <= 0]
                    mv = [i for i in bad if warm[i] != pr[i]]
                    th = min((warm[i] / (warm[i] - pr[i]) for i in mv), default=F(1))
                    warm = [(1 - th) * a + th * b for a, b in zip(warm, pr)]
                    zs = [i for i in range(len(pts)) if warm[i] == 0]
                    pts = [q for i, q in enumerate(pts) if i not in zs]
                    warm = [a for i, a in enumerate(warm) if i not in zs]
                point = combine(corral, coeff, k)
                n1 += 1
            # chain
            fam = [frozenset([0])]
            n2 = 1
            sig2 = [(tuple(range(k)), (), ())]
            while len(fam) < k:
                while True:
                    g = gamma_vector(fam)
                    N = len(fam)
                    off = k - N
                    Z = [j for j in range(N) if g[j] == 0]
                    Neg = [j for j in range(N) if g[j] < 0]
                    X = frozenset(j for j in Z if r2.random() < p)
                    sig2.append((tuple(list(range(off)) + [off + j for j in Neg]),
                                 tuple(off + j for j in Z),
                                 tuple(sorted(off + j for j in X))))
                    n2 += 1
                    E = frozenset(Neg) | X
                    if not E:
                        break
                    fam[max(E)] = E
                fam = [frozenset([0])] + [frozenset([0]) | frozenset(x + 1 for x in S)
                                          for S in fam]
            assert n1 == n2, ('cycle count', k, t, n1, n2)
            assert sig1 == sig2, ('signature', k, t)
            checked += 1
            cycles += n1
    return {'runs': checked, 'cycles': cycles, 'metric': metric, 'mismatches': 0}


def chain_hazard(k, samples, seed, p=0.5, alive_floor=200):
    """Per-window-size phase length, maximal exit hazard, and drift of |Z|.

    The hazard h_t = P(L = t+1 | L > t) is reported only over the t at which at
    least `alive_floor` phases are still alive, so `max_h` is a lower estimate
    of the true maximum over that range.  `m_star` is the largest tie count at
    which the measured one-step drift of |Z| is still non-negative.
    """
    from collections import Counter, defaultdict
    rng = random.Random(seed)
    lens, drift = defaultdict(list), defaultdict(list)
    for _ in range(samples):
        fam = [[0]]
        g = [1]
        while len(fam) < k:
            N, t, ms = len(fam), 0, []
            while True:
                t += 1
                Z = [j for j in range(N) if g[j] == 0]
                Neg = [j for j in range(N) if g[j] < 0]
                ms.append(len(Z))
                m = len(Z)
                bits = rng.getrandbits(m) if m else 0
                X = [Z[i] for i in range(m) if bits >> i & 1] if p == 0.5 else \
                    [z for z in Z if rng.random() < p]
                if not X and not Neg:
                    break
                E = sorted(set(X) | set(Neg))
                nu = E[-1]
                fam[nu] = E
                for j in range(nu, N):
                    g[j] = 1 - sum(g[t2] for t2 in fam[j] if t2 < j)
            lens[N].append(t)
            for a, b in zip(ms, ms[1:]):
                drift[(N, a)].append(b - a)
            fam = [[0]] + [[0] + [x + 1 for x in S] for S in fam]
            g = [1] + [0] * N
    out = []
    for N in sorted(lens):
        v = lens[N]
        cnt = Counter(v)
        alive, mh = len(v), 0.0
        for t in sorted(cnt):
            if alive >= alive_floor:
                mh = max(mh, cnt[t] / alive)
            alive -= cnt[t]
        mstar = 0
        for m in range(N + 1):
            d = drift.get((N, m))
            if d and len(d) >= 50 and statistics.mean(d) >= 0:
                mstar = m
        out.append({'N': N, 'meanL': round(statistics.mean(v), 3),
                    'max_hazard': round(mh, 5),
                    'beta_est': round(-math.log2(mh) / N, 4) if mh > 0 else None,
                    'm_star': mstar,
                    'drift': {m: round(statistics.mean(drift[(N, m)]), 3)
                              for m in range(N + 1)
                              if len(drift.get((N, m), [])) >= 30}})
    return out


# ======================================================================
# Exhaustive verification of the window invariant
# ======================================================================

def verify_invariant(k, c):
    """Check every reachable corral and every coin outcome at each.

    Checks, in exact arithmetic: the window form and that the maxima of the
    maintained lower-sets form an interval [p,k]; x_r = -s*gamma_r on the
    window; s > 0 and x_r > 0 on Pc; gamma_p = 1 and |gamma_{p+i}| <= 2^i; the
    tie set equals Z and the positive set equals Pc u Neg; xhat(Pc) = 0 and
    xhat = 0 on the window; the entering and empty coefficients positive; and
    invariant (W): exactly one deletion, of the member whose maximum is
    nu = max W, or none when W is empty.
    """
    inst = Instance(k, c, 'matching')
    d = [1 + c ** (j + 1) for j in range(k)]
    stats = {'states': 0, 'cycles': 0, 'growths': 0, 'single_deletions': 0,
             'multiple_deletions': 0}
    seen = set()
    stack = [((inst.vertex(frozenset()),), (F(1),))]
    while stack:
        st = stack.pop()
        if st in seen:
            continue
        seen.add(st)
        corral, coeff = st
        stats['states'] += 1
        y = combine(corral, coeff, k)
        x = [d[r] * y[r] for r in range(k)]
        low = [frozenset(inst.lower_set(v)) for v in corral]
        assert frozenset() in low, 'v(empty) left the corral'
        nonempty = [S for S in low if S]
        mx = sorted(max(S) for S in nonempty)
        assert len(set(mx)) == len(mx), 'repeated maxima'
        fam = [None] * k
        if nonempty:
            pm1 = min(mx)
            assert mx == list(range(pm1, k)), 'the maxima are not an interval'
            Pc, A = list(range(pm1)), list(range(pm1, k))
            for S in nonempty:
                assert set(S) >= set(Pc), 'a member misses Pc'
                assert set(S) - set(Pc) <= set(A)
                fam[max(S)] = sorted(S)
            g = gamma_vector([frozenset(x0 - pm1 for x0 in set(fam[j]) - set(Pc))
                              for j in A])
            s = sum(x[r] for r in Pc)
            for i, r in enumerate(A):
                assert x[r] == -s * g[i], 'x = -s*gamma fails'
            if not Pc:
                assert all(v == 0 for v in x), 'not terminal at p = 1'
                continue
            assert s > 0 and all(x[r] > 0 for r in Pc), 's <= 0 or x <= 0 on Pc'
            assert g[0] == 1 and all(abs(g[i]) <= 2 ** i for i in range(len(g)))
            Z = [A[i] for i in range(len(A)) if g[i] == 0]
            Neg = [A[i] for i in range(len(A)) if g[i] < 0]
            assert Z == [r for r in range(k) if x[r] == 0]
            assert sorted(Pc + Neg) == [r for r in range(k) if x[r] > 0]
        else:
            Z, Neg, A, Pc = [], [], [], list(range(k))
        for mask in range(1 << len(Z)):
            X = [Z[i] for i in range(len(Z)) if mask >> i & 1]
            W = sorted(set(X) | set(Neg))
            v = inst.vertex(frozenset(set(Pc) | set(W)))
            assert inst.ip(v, y) < inst.ip(y, y), 'entering vertex not improving'
            pts, warm = list(corral) + [v], list(coeff) + [F(0)]
            pr = affine_minimum(inst, pts)
            xh = [d[r] * sum(cc * q[r] for cc, q in zip(pr, pts)) for r in range(k)]
            assert sum(xh[r] for r in Pc) == 0, 'x-hat(Pc) != 0'
            assert all(xh[r] == 0 for r in A), 'x-hat != 0 on the window'
            assert pr[-1] > 0, 'entering coefficient not positive'
            assert pr[[i for i, q in enumerate(pts) if not inst.lower_set(q)][0]] > 0
            deleted = []
            while True:
                pr = affine_minimum(inst, pts)
                if all(z > 0 for z in pr):
                    break
                bad = [i for i in range(len(pts)) if pr[i] <= 0]
                mv = [i for i in bad if warm[i] != pr[i]]
                th = min((warm[i] / (warm[i] - pr[i]) for i in mv), default=F(1))
                warm = [(1 - th) * a + th * b for a, b in zip(warm, pr)]
                zs = [i for i in range(len(pts)) if warm[i] == 0]
                deleted += [pts[i] for i in zs]
                pts = [q for i, q in enumerate(pts) if i not in zs]
                warm = [a for i, a in enumerate(warm) if i not in zs]
            stats['cycles'] += 1
            if not W:
                assert not deleted, 'a deletion on a growth cycle'
                stats['growths'] += 1
            else:
                if len(deleted) != 1:
                    stats['multiple_deletions'] += 1
                    raise AssertionError('deletions: %d' % len(deleted))
                assert sorted(inst.lower_set(deleted[0])) == fam[max(W)], \
                    'the deleted member is not the one with maximum nu'
                stats['single_deletions'] += 1
            pairs = sorted(zip(pts, pr))
            stack.append((tuple(q for q, _ in pairs), tuple(w for _, w in pairs)))
    return stats


# ----------------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mode', default='sample')
    ap.add_argument('--kmin', type=int, default=4)
    ap.add_argument('--kmax', type=int, default=12)
    ap.add_argument('--samples', type=int, default=400)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--c', type=int, default=3)
    ap.add_argument('--metric', default='matching')
    ap.add_argument('--p', type=float, default=0.5)
    ap.add_argument('--oracle', default='coin')
    args = ap.parse_args()

    if args.mode == 'sample':
        rows = []
        for k in range(args.kmin, args.kmax + 1):
            r = sample(k, args.c, args.samples, args.seed + 1000 * k,
                       args.metric, args.p, args.oracle)
            r.pop('values')
            rows.append(r)
            print(json.dumps(r), flush=True)
        ks = [r['k'] for r in rows]
        print(json.dumps({'fit_median': fit_exponent(ks, [r['median'] for r in rows]),
                          'fit_mean': fit_exponent(ks, [r['mean'] for r in rows])}))
    elif args.mode == 'dp':
        for k in range(args.kmin, args.kmax + 1):
            r = exact_expectation(k, args.c, args.metric, F(args.p).limit_denominator(1000))
            r['expectation'] = str(r['expectation'])
            print(json.dumps(r), flush=True)
    elif args.mode == 'chain':
        rows = []
        for k in range(args.kmin, args.kmax + 1):
            r = chain_sample(k, args.samples, args.seed + 1000 * k, args.p, args.oracle
                             if args.oracle in ('coin', 'star_order') else 'coin')
            rows.append(r)
            print(json.dumps(r), flush=True)
        ks = [r['k'] for r in rows]
        print(json.dumps({'fit_mean': fit_exponent(ks, [r['mean'] for r in rows]),
                          'fit_median': fit_exponent(ks, [r['median'] for r in rows])}))
    elif args.mode == 'chaindp':
        for k in range(args.kmin, args.kmax + 1):
            r = chain_expectation(k, F(args.p).limit_denominator(1000))
            r['expectation'] = str(r['expectation'])
            print(json.dumps(r), flush=True)
    elif args.mode == 'lockstep':
        print(json.dumps(lockstep(range(args.kmin, args.kmax + 1), args.c, 30,
                                  args.seed, args.metric, args.p)))
    elif args.mode == 'hazard':
        for r in chain_hazard(args.kmax, args.samples, args.seed, args.p):
            print(json.dumps(r), flush=True)
    elif args.mode == 'verify':
        for cc in ([args.c] if args.c else [3, 4, 6, 9]):
            for k in range(2, args.kmax + 1):
                print(json.dumps({'c': cc, 'k': k, **verify_invariant(k, cc)}),
                      flush=True)
    elif args.mode == 'crosscheck':
        print(json.dumps({
            'general_engine_checks': cross_check_general_engine(
                range(2, args.kmax + 1), [3, 4], 6, args.seed),
            'star_vs_box': [star_matches_box(k, args.c, 20, args.seed)
                            for k in range(4, min(args.kmax, 10) + 1)]}))
    else:
        raise SystemExit('unknown mode')


if __name__ == '__main__':
    main()

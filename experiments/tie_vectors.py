"""Exhaustive scan over FIXED tie vectors for Wolfe/linopt on f_{k,c}.

Setting.  By `lem:blocks`(3)-(4) the Wolfe/linopt run
on B(f_{k,c}) from v(empty) is the minimum-norm-point run on the box
prod_{r=1}^k [-c^r, 1], and the greedy oracle is tied in block r exactly when
the box iterate has y_r = 0.  An order-based oracle resolves every tie the same
way at every call: a fixed vector tau in {l,u}^k, tau_r = l meaning the
"counting" choice l_r = -c^r.  tau = all-l is `thm:counter` (2^(k-1) cycles),
tau = all-u gives k.

This script computes T(tau) exactly for every tau.  Three engines:

  * `chain`   -- the c-free combinatorial chain, specialised to a fixed tau by
                 X = Z n {r : tau_r = l}.  Fast; used for the k = 1..12 scan.
  * `box`     -- the exact rational Wolfe/linopt engine of
                 experiments/random_ties.py on the box (metric 'matching')
                 and on the star (metric 'star').
  * `general` -- the honest greedy oracle on B(f) itself
                 (experiments/base_polytope_wolfe.py), via
                 random_ties.cross_check_general_engine.

Everything is exact (int / fractions.Fraction).

Modes:
  python3 -B experiments/tie_vectors.py --mode table   --kmax 12
  python3 -B experiments/tie_vectors.py --mode box     --kmax 8 --c 3
  python3 -B experiments/tie_vectors.py --mode general --kmax 6
  python3 -B experiments/tie_vectors.py --mode star    --kmax 8 --c 3
  python3 -B experiments/tie_vectors.py --mode words   --mmax 10
  python3 -B experiments/tie_vectors.py --mode hankel  --mmax 10
"""
from fractions import Fraction as Fr
from itertools import product
import argparse
import json
import os
import statistics
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


# ------------------------------------------------------------------ the chain

def phase_lengths(k, tau):
    """Cycles spent at each window size N = 1..k-1 under the fixed vector tau.

    tau is a 0/1 tuple of length k, tau[r-1] = 1 meaning tau_r = l.
    State: window A = [p,k] relabelled 0..N-1 (local i <-> coordinate p+i),
    sets F_j with max F_j = j, gamma = M^{-1} 1.
    """
    fam = [[0]]
    g = [1]
    out = []
    N = 1
    while N < k:
        p = k - N + 1
        L = 0
        while True:
            L += 1
            Z = [j for j in range(N) if g[j] == 0]
            X = [z for z in Z if tau[(p + z) - 1] == 1]
            Neg = [j for j in range(N) if g[j] < 0]
            if not X and not Neg:
                break                      # the window grows
            E = sorted(set(X) | set(Neg))  # W = Neg u X
            nu = E[-1]
            fam[nu] = E                    # the new window set
            for j in range(nu, N):
                g[j] = 1 - sum(g[t] for t in fam[j] if t < j)
        out.append(L)
        fam = [[0]] + [[0] + [x + 1 for x in S] for S in fam]
        g = [1] + [0] * N
        N += 1
    return out


def T_chain(k, tau):
    return 1 + sum(phase_lengths(k, tau))


# ------------------------------------------------------- the exact box engine

def T_box(k, c, tau, metric='matching'):
    from random_ties import Instance, wolfe
    inst = Instance(k, c, metric)
    res = wolfe(inst, inst.vertex(frozenset()),
                lambda tied, st: frozenset(j for j in tied if tau[j]))
    assert res['terminated']
    return res['major_cycles']


# ------------------------------------------------------------------- the scan

def table(kmax):
    rows = []
    for k in range(1, kmax + 1):
        vals = [T_chain(k, tau) for tau in product([0, 1], repeat=k)]
        dist = {}
        for v in vals:
            dist[v] = dist.get(v, 0) + 1
        tot = sum(vals)
        rows.append({
            'k': k,
            'vectors': len(vals),
            'min': min(vals),
            'max': max(vals),
            'sum': tot,
            'mean': str(Fr(tot, len(vals))),
            'mean_float': tot / len(vals),
            'median': statistics.median(vals),
            'distinct_values': len(dist),
            'distribution': dict(sorted(dist.items())),
            'ge_2^(k/2)': sum(1 for v in vals if v * v >= 2 ** k),
        })
    return rows


# ------------------------------------------------------ the word function f(w)

def f_word(w):
    """Length of the phase whose tie word is w (bottom-to-top), exactly.

    The phase with window [p,k] consults only tau_{p+1},...,tau_k, and it is
    preceded by the phases whose tie words are the shorter suffixes of the same
    word; so the whole history, hence the phase length, depends on w alone.
    Realised here with k = |w| + 2 and tau = (u, u, w).
    """
    m = len(w)
    return phase_lengths(m + 2, (0, 0) + tuple(w))[-1]


def f_table(mmax):
    return {w: f_word(w) for m in range(mmax + 1) for w in product([0, 1], repeat=m)}


# ------------------------------------------------ Hankel rank / linear rep

def _rref(mat):
    mat = [list(row) for row in mat]
    R = len(mat)
    C = len(mat[0]) if R else 0
    r = 0
    piv = []
    for c in range(C):
        p = None
        for i in range(r, R):
            if mat[i][c] != 0:
                p = i
                break
        if p is None:
            continue
        mat[r], mat[p] = mat[p], mat[r]
        pv = mat[r][c]
        mat[r] = [x / pv for x in mat[r]]
        for i in range(R):
            if i != r and mat[i][c] != 0:
                fq = mat[i][c]
                mat[i] = [a - fq * b for a, b in zip(mat[i], mat[r])]
        piv.append(c)
        r += 1
    return mat, piv


def hankel(mmax, prefix_len=4, suffix_len=6):
    """Rank of the Hankel matrix of f, and a minimal linear representation."""
    assert prefix_len + suffix_len <= mmax
    F = f_table(mmax)
    sufs = [w for n in range(suffix_len + 1) for w in product([0, 1], repeat=n)]
    pres = [w for n in range(prefix_len + 1) for w in product([0, 1], repeat=n)]

    def row(x):
        return [Fr(F[x + y]) for y in sufs]

    rank = len(_rref([row(x) for x in pres])[1])
    basis = []
    for x in pres:
        if len(_rref([row(b) for b in basis] + [row(x)])[1]) > len(basis):
            basis.append(x)
        if len(basis) == rank:
            break

    def coords(v):
        n = len(basis)
        A = [[row(basis[j])[i] for j in range(n)] + [v[i]] for i in range(len(v))]
        red, piv = _rref(A)
        assert len(piv) == n and piv[-1] < n, 'inconsistent'
        z = [Fr(0)] * n
        for i, c in enumerate(piv):
            z[c] = red[i][n]
        for i in range(len(v)):
            assert sum(row(basis[j])[i] * z[j] for j in range(n)) == v[i]
        return z

    A = {}
    for letter in (1, 0):
        A[letter] = [coords(row(b + (letter,))) for b in basis]
    out = {'rank': rank,
           'basis': [''.join('l' if t else 'u' for t in b) for b in basis],
           'f_on_basis': [F[b] for b in basis],
           'A_l': [[str(x) for x in r] for r in A[1]],
           'A_u': [[str(x) for x in r] for r in A[0]],
           'v_empty': [str(x) for x in coords(row(()))]}

    # check the representation reproduces every f(w), |w| <= mmax
    fv = [Fr(F[b]) for b in basis]
    v0 = coords(row(()))
    bad = 0
    for w, val in F.items():
        v = v0
        for ch in w:
            M = A[ch]
            v = [sum(v[i] * M[i][j] for i in range(rank)) for j in range(rank)]
        if sum(a * b for a, b in zip(v, fv)) != val:
            bad += 1
    out['representation_mismatches'] = bad
    out['words_checked'] = len(F)

    # averaged transfer matrix and the mean recursion
    S = [[(A[1][i][j] + A[0][i][j]) / 2 for j in range(rank)] for i in range(rank)]
    out['S'] = [[str(x) for x in r] for r in S]
    phi, v = [], v0
    for _ in range(mmax + 1):
        phi.append(sum(a * b for a, b in zip(v, fv)))
        v = [sum(v[i] * S[i][j] for i in range(rank)) for j in range(rank)]
    out['phi'] = [str(x) for x in phi]          # phi_j = mean of f over |w| = j
    out['E'] = [str(sum(phi[:j + 1])) for j in range(mmax + 1)]  # E_tau[T_{j+2}]
    out['char_poly_of_S'] = charpoly(S)
    return out


def charpoly(S):
    """Characteristic polynomial coefficients of a small exact matrix."""
    n = len(S)
    # Faddeev-LeVerrier
    M = [[Fr(0)] * n for _ in range(n)]
    coeffs = [Fr(1)]
    for i in range(n):
        M = [[sum(S[a][t] * M[t][b] for t in range(n)) + (coeffs[-1] if a == b else 0)
              for b in range(n)] for a in range(n)]
        AM = [[sum(S[a][t] * M[t][b] for t in range(n)) for b in range(n)]
              for a in range(n)]
        coeffs.append(-sum(AM[a][a] for a in range(n)) / (i + 1))
    return [str(x) for x in coeffs]


# ----------------------------------------------------------------- crosschecks

def cross_box(kmax, c, metric='matching'):
    n = 0
    for k in range(1, kmax + 1):
        for tau in product([0, 1], repeat=k):
            a = T_chain(k, tau)
            b = T_box(k, c, tau, metric)
            assert a == b, (k, c, tau, a, b, metric)
            n += 1
    return {'metric': metric, 'c': c, 'kmax': kmax, 'tie_vectors_checked': n}


def cross_star(kmax, c):
    """Star family of the paper: same counts, all tie vectors."""
    n = 0
    for k in range(1, kmax + 1):
        for tau in product([0, 1], repeat=k):
            a = T_box(k, c, tau, 'matching')
            b = T_box(k, c, tau, 'star')
            assert a == b, (k, c, tau, a, b)
            n += 1
    return {'c': c, 'kmax': kmax, 'tie_vectors_checked': n, 'star_equals_box': True}


def cross_general(kmax, c):
    """The honest greedy oracle on B(f) itself, over all tie vectors."""
    from base_polytope_wolfe import wolfe_base
    from base_polytope_audit import family, tie_order
    n = 0
    for k in range(2, kmax + 1):
        nn, f, _, _ = family(k, c)
        for tau in product([0, 1], repeat=k):
            fast = T_chain(k, tau)
            slow = wolfe_base(nn, f, start=list(range(nn)),
                              tie=tie_order(k, tau), max_cycles=8 * 2 ** k)
            assert slow['terminated'] and slow['major_cycles'] == fast, (k, tau)
            n += 1
    return {'c': c, 'kmax': kmax, 'tie_vectors_checked': n}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mode', default='table')
    ap.add_argument('--kmax', type=int, default=12)
    ap.add_argument('--mmax', type=int, default=10)
    ap.add_argument('--c', type=int, default=3)
    a = ap.parse_args()
    if a.mode == 'table':
        print(json.dumps(table(a.kmax), indent=1))
    elif a.mode == 'box':
        print(json.dumps(cross_box(a.kmax, a.c)))
    elif a.mode == 'star':
        print(json.dumps(cross_star(a.kmax, a.c)))
    elif a.mode == 'general':
        print(json.dumps(cross_general(a.kmax, a.c)))
    elif a.mode == 'words':
        F = f_table(a.mmax)
        print(json.dumps({''.join('l' if t else 'u' for t in w): v
                          for w, v in sorted(F.items(), key=lambda kv: (len(kv[0]), kv[0]))}))
    elif a.mode == 'hankel':
        print(json.dumps(hankel(a.mmax), indent=1))
    else:
        raise SystemExit('unknown mode')


if __name__ == '__main__':
    main()

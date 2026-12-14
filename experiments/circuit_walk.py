"""Exact supplied-target circuit walks; this is NOT an LP optimizer.

Adapted from Natura, arXiv:2602.06958v2, Algorithm 1. Differences:
* reset the reference when either the trapped set or nonbasic support changes;
* use tau=1/(64*m**3), lam=1/(16*m**2);
* construct conformal decompositions using only rational linear algebra.

Run: python experiments/circuit_walk.py
The assertions audit geometry, decomposition, and every progress invariant.
"""

from fractions import Fraction as F
import json
import random


def vec(xs):
    return [F(x) for x in xs]


def matvec(a, x):
    return [sum((ai * xi for ai, xi in zip(row, x)), F(0)) for row in a]


def sub(x, y):
    return [xi - yi for xi, yi in zip(x, y)]


def kernel(a, columns):
    """RREF nullspace basis on selected columns, embedded in original space."""
    n = len(a[0])
    rows = [[F(row[j]) for j in columns] for row in a]
    pivots = []
    r = 0
    for j in range(len(columns)):
        k = next((k for k in range(r, len(rows)) if rows[k][j]), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        d = rows[r][j]
        rows[r] = [v / d for v in rows[r]]
        for k in range(len(rows)):
            if k != r:
                d = rows[k][j]
                rows[k] = [v - d * w for v, w in zip(rows[k], rows[r])]
        pivots.append(j)
        r += 1
    result = []
    for j in range(len(columns)):
        if j in pivots:
            continue
        h = [F(0)] * n
        h[columns[j]] = F(1)
        for k, p in enumerate(pivots):
            h[columns[p]] = -rows[k][j]
        result.append(h)
    return result


def normalize(g):
    """Use rational divisions only; positive scaling preserves orientation."""
    scale = abs(next(gi for gi in g if gi))
    return [gi / scale for gi in g]


def conformal(g, r):
    return all((not gi) or (ri and gi * ri > 0) for gi, ri in zip(g, r))


def elementary(a, r):
    """Find a sign-consistent elementary vector, with no optimization oracle."""
    assert any(r) and not any(matvec(a, r))
    anchor = next(i for i, ri in enumerate(r) if ri)
    g = r[:]
    while True:
        # h_anchor=0 keeps the anchor fixed while another coordinate vanishes.
        columns = [i for i, gi in enumerate(g) if gi and i != anchor]
        hs = kernel(a, columns)
        if not hs:
            break
        h = hs[0]
        if not any(gi * hi < 0 for gi, hi in zip(g, h)):
            h = [-hi for hi in h]
        theta = min(-gi / hi for gi, hi in zip(g, h) if gi * hi < 0)
        old_support = sum(bool(gi) for gi in g)
        g = [gi + theta * hi for gi, hi in zip(g, h)]
        assert g[anchor] == r[anchor]
        assert conformal(g, r)
        assert sum(bool(gi) for gi in g) < old_support
    g = normalize(g)
    assert len(kernel(a, [i for i, gi in enumerate(g) if gi])) == 1
    return g


def decompose(a, u):
    r = u[:]
    parts = []
    dim = len(kernel(a, [i for i, ui in enumerate(u) if ui]))
    while any(r):
        g = elementary(a, r)
        alpha = min(abs(ri / gi) for ri, gi in zip(r, g) if gi)
        part = [alpha * gi for gi in g]
        r = sub(r, part)
        assert conformal(r, u)
        parts.append(part)
    assert len(parts) <= dim
    assert [sum(col, F(0)) for col in zip(*parts)] == u if parts else not any(u)
    return parts


def augment(x, g):
    assert any(gi < 0 for gi in g)
    alpha = min(-xi / gi for xi, gi in zip(x, g) if gi < 0)
    assert alpha > 0, (x, g)
    out = [xi + alpha * gi for xi, gi in zip(x, g)]
    assert min(out) >= 0
    return out, alpha


def bits(x):
    return max((max(abs(v.numerator).bit_length(), v.denominator.bit_length())
                for v in x), default=0)


def step_limit(m, n):
    # An integer-only bound; 8*m*(m+1) exceeds m*ln(64*m**4) for m>=2.
    return max(0, n - 2 * m) + (2 * m + 1) * (8 * m * (m + 1) + 1)


def elimination_direction(a, x, v, ref, nonbasic):
    m = len(a)
    lam = F(1, 16 * m**2)
    q = max((i for i in nonbasic if ref[i]), key=lambda i: x[i] / ref[i])
    rho = x[q] / ref[q]
    assert 0 < rho <= F(1, 64 * m**3)
    y = [xi + rho / (1 - rho) * (xi - ri) for xi, ri in zip(x, ref)]
    z = [yi + lam * (vi - yi) for yi, vi in zip(y, v)]
    assert all(z[i] <= 0 for i in nonbasic) and z[q] == 0
    parts = decompose(a, sub(z, x))
    g = max(parts, key=lambda h: -h[q])
    return g, parts, max(bits(y), bits(z))


def walk(a, start, target, basis, reset_on_zero=True):
    m, n = len(a), len(a[0])
    assert m >= 2 and len(basis) == m and len(set(basis)) == m
    assert not kernel(a, basis)
    x, v = vec(start), vec(target)
    b = matvec(a, x)
    assert min(x) >= 0 and min(v) >= 0 and matvec(a, v) == b
    nonbasic = [i for i in range(n) if i not in basis]
    assert all(v[i] == 0 for i in nonbasic)
    trace = []
    peak = max(bits(x), bits(v))
    tau = F(1, 64 * m**3)

    def support(y):
        return {i for i in nonbasic if y[i]}

    def trapped(y):
        return {i for i in basis if y[i] <= m * v[i]}

    while len(support(x)) > m:
        g = elementary(a, kernel(a, sorted(support(x)))[0])
        if all(gi >= 0 for gi in g):
            g = [-gi for gi in g]
        old = x[:]
        x, alpha = augment(x, g)
        assert support(x) < support(old)
        assert matvec(a, x) == b
        peak = max(peak, bits(x))
        trace.append({"kind": "support", "x": x[:], "alpha": alpha})

    ref = x[:]
    previous_t, previous_s = set(), support(x)
    while x != v:
        t, s = trapped(x), support(x)
        assert previous_t <= t
        if t != previous_t or (reset_on_zero and s != previous_s):
            ref = x[:]
        previous_t, previous_s = t, s
        live_ref = [i for i in nonbasic if ref[i]]
        assert live_ref
        q = max(live_ref, key=lambda i: x[i] / ref[i])
        rho = x[q] / ref[q]
        assert rho > 0
        before = sum((x[i] / ref[i] for i in live_ref), F(0))
        if rho > tau:
            kind = "norm"
            parts = decompose(a, sub(v, x))
            g = max(parts, key=lambda h: sum(-h[i] / ref[i] for i in live_ref))
        else:
            kind = "elimination"
            g, parts, aux_bits = elimination_direction(a, x, v, ref, nonbasic)
            peak = max(peak, aux_bits)
        peak = max(peak, *(bits(h) for h in parts))
        assert 1 <= len(parts) <= m
        assert all(g[i] <= 0 for i in nonbasic)
        old = x[:]
        x, alpha = augment(x, g)
        assert alpha <= m
        assert matvec(a, x) == b
        assert t <= trapped(x)
        assert support(x) <= s
        assert all(x[i] <= old[i] for i in range(n) if v[i] == 0)
        if kind == "norm":
            assert alpha >= 1
            after = sum((x[i] / ref[i] for i in live_ref), F(0))
            assert after <= (1 - F(1, m)) * before
        else:
            assert support(x) < s or t < trapped(x)
            assert not any(old[i] and x[i] == 0 for i in t)
        peak = max(peak, bits(x))
        trace.append({"kind": kind, "x": x[:], "alpha": alpha})
        assert len(trace) <= step_limit(m, n)
    return {"steps": len(trace), "counts": {kind: sum(t["kind"] == kind for t in trace)
            for kind in ("support", "norm", "elimination")},
            "peak_observed_bits": peak, "trace": trace}


def unsafe_freezing_witness():
    a = [vec([1, 2, 1, 0]), vec([2, 1, 0, 1])]
    x = vec([F(1, 10), F(1, 10), F(27, 10), F(27, 10)])
    g, c = vec([-1, 2, -3, 0]), vec([-1, -1, 0, 0])
    v, dual = vec([1, 1, 0, 0]), vec([-F(1, 3), -F(1, 3)])
    out, alpha = augment(x, g)
    b = matvec(a, x)
    slack = sub(c, matvec(list(zip(*a)), dual))
    dot = lambda u, w: sum((ui * wi for ui, wi in zip(u, w)), F(0))
    assert not any(matvec(a, g)) and len(kernel(a, [0, 1, 2])) == 1
    assert matvec(a, v) == b and min(slack) >= 0
    assert dot(c, v) == dot(b, dual) == -2
    assert out[0] == 0 and dot(c, out) < dot(c, x)
    restricted = vec([0, F(3, 2), 0, F(3, 2)])
    assert matvec(a, restricted) == b and dot(c, restricted) == -F(3, 2)
    return {"start": x, "circuit": g, "alpha": alpha, "next": out,
            "objective_before": dot(c, x), "objective_after": dot(c, out),
            "optimum": v, "optimal_value": dot(c, v), "dual": dual,
            "dual_slack": slack, "restricted_optimum": restricted,
            "restricted_value": dot(c, restricted)}


def branch_checks(rng):
    """Valid elimination states; no claim they arise in the random walks."""
    total = 0
    for trial in range(100):
        m = 2 + trial % 4
        k = 1 + trial % m
        extra = [[F(rng.randrange(-20, 21), rng.randrange(1, 10))
                  for _ in range(k)] for _ in range(m)]
        ref_n = [F(rng.randrange(1, 10), rng.randrange(1, 10)) for _ in range(k)]
        b = [1 + sum(abs(c * u) for c, u in zip(row, ref_n)) for row in extra]
        x_n = [u * F(rng.randrange(1, 10), 10 * 64 * m**3) for u in ref_n]
        a = [[F(i == j) for j in range(m)] + extra[i] for i in range(m)]
        ref, x, v = sub(b, matvec(extra, ref_n)) + ref_n, sub(b, matvec(extra, x_n)) + x_n, b + [F(0)] * k
        assert matvec(a, ref) == matvec(a, x) == matvec(a, v)
        assert all(0 <= ref[i] <= m * v[i] and 0 <= x[i] <= m * v[i]
                   for i in range(m))
        g, parts, _ = elimination_direction(a, x, v, ref, list(range(m, m + k)))
        out, alpha = augment(x, g)
        assert len(parts) <= m and alpha <= m
        assert matvec(a, out) == b
        assert any(out[i] == 0 for i in range(m, m + k))
        assert all(0 < out[i] <= m * v[i] for i in range(m))
        total += 1

    # The old trapped/support inequalities alone do not ensure positive steps
    # if a zeroed nonbasic coordinate has a positive saved reference value.
    a = [vec([1, 0, 1, -1]), vec([0, 1, -1, 2])]
    delta = F(1, 1024)
    v, ref = vec([1, 1, 0, 0]), vec([1, 0, 1, 1])
    x = vec([1 + delta, 1 - 2 * delta, 0, delta])
    assert matvec(a, v) == matvec(a, ref) == matvec(a, x)
    g, _, _ = elimination_direction(a, x, v, ref, [2, 3])
    alpha = min(-xi / gi for xi, gi in zip(x, g) if gi < 0)
    assert alpha == 0
    return {"valid_elimination_states": total,
            "stale_reference_state": {"A": a, "target": v, "reference": ref,
                                      "x": x, "selected_direction": g,
                                      "maximum_feasible_step": alpha,
                                      "reachable_from_algorithm": "not established"}}


def degeneracy_checks():
    a = [vec([1, 0, -1, 0]), vec([0, 1, 0, 1])]
    x, v = vec([2, 0, 2, 1]), vec([0, 1, 0, 0])
    c = vec([1, 0, 0, 1])
    result = walk(a, x, v, [0, 1])
    cost = lambda w: sum(ci * wi for ci, wi in zip(c, w))
    previous = cost(x)
    for step in result["trace"]:
        assert cost(step["x"]) <= previous
        previous = cost(step["x"])
    # A basis for an optimal singleton vertex need not be dual optimal.
    a2 = [vec([1, 0, 1]), vec([0, 1, 0])]
    forced_dual = vec([1, 0])
    slack = sub(vec([1, 0, 0]), matvec(list(zip(*a2)), forced_dual))
    assert slack == vec([0, 0, -1])
    # Zero columns and rank-deficient submatrices are valid decomposition inputs.
    for a3, u in [([vec([0, 0, 0]), vec([0, 0, 0])], vec([1, -2, 3])),
                  ([vec([1, 2, 0]), vec([2, 4, 0])], vec([2, -1, 7])),
                  ([vec([1, 0]), vec([0, 1])], vec([0, 0]))]:
        decompose(a3, u)
    return {"degenerate_target_walk_steps": result["steps"],
            "arbitrary_basis_forced_dual_slack": slack,
            "rank_deficient_or_zero_decomposition_inputs": 3}


def main():
    rng = random.Random(20260908)
    cases = []
    for trial in range(180):
        m = 2 + trial % 4
        k = 1 + trial % (2 * m + 1)
        extra = [[F(rng.randrange(-9, 10), rng.randrange(1, 8))
                  for _ in range(k)] for _ in range(m)]
        u = [F(rng.randrange(0, 8), rng.randrange(1, 8)) for _ in range(k)]
        cu = matvec(extra, u)
        b = [max(F(0), ci) + F(rng.randrange(0, 5)) for ci in cu]
        a = [[F(i == j) for j in range(m)] + extra[i] for i in range(m)]
        start = sub(b, cu) + u
        target = b + [F(0)] * k
        result = walk(a, start, target, list(range(m)))
        cases.append({"m": m, "n": m + k, **{key: val for key, val in result.items()
                                              if key != "trace"}})
    height_cases = []
    for power in (2, 8, 32, 128, 512):
        q = 10**power
        a = [vec([1, 0, q, -q - 1]), vec([0, 1, -q - 1, q])]
        r = walk(a, vec([q + 1, q + 1, q, q]), vec([1, 1, 0, 0]), [0, 1])
        height_cases.append({"power_of_ten": power, "steps": r["steps"],
                             "peak_observed_bits": r["peak_observed_bits"]})
    output = {"algorithm": "supplied-target adaptation; no optimization oracle",
              "seed": 20260908, "random_cases": len(cases),
              "total_steps": sum(c["steps"] for c in cases),
              "maximum_steps": max(c["steps"] for c in cases),
              "counts": {kind: sum(c["counts"][kind] for c in cases)
                         for kind in ("support", "norm", "elimination")},
              "peak_observed_bits": max(c["peak_observed_bits"] for c in cases),
              "height_family": height_cases,
              "branch_checks": branch_checks(rng),
              "degeneracy_checks": degeneracy_checks(),
              "unsafe_freezing": unsafe_freezing_witness()}
    print(json.dumps(output, indent=2, default=str))


if __name__ == "__main__":
    main()

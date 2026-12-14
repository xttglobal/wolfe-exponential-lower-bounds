"""Exact audits of certificate reductions and perturbed-cost variable fixing.

The reference feasibility/optimization solvers ENUMERATE BASES and can take
exponential time. They validate the reductions; they do not solve the strongly
polynomial LP goal. No iteration bound is inferred from these finite tests.

Run: python experiments/dual_certificates.py
"""

from fractions import Fraction as F
from itertools import combinations
import json
import random

from circuit_walk import kernel, matvec, normalize, sub, vec


def dot(u, v):
    return sum((ui * vi for ui, vi in zip(u, v)), F(0))


def transpose(a):
    return list(map(list, zip(*a)))


def solve_square(a, b):
    n = len(a)
    rows = [vec(row) + [F(bi)] for row, bi in zip(a, b)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        scale = rows[j][j]
        rows[j] = [v / scale for v in rows[j]]
        for i in range(n):
            if i != j:
                scale = rows[i][j]
                rows[i] = [v - scale * w for v, w in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def verify_equality_certificate(a, b, c, result):
    """Check only the output contract, including matrices with empty dimensions."""
    m, n = len(b), len(c)
    adjoint = lambda y: [sum((a[i][j] * y[i] for i in range(m)), F(0))
                         for j in range(n)]
    if result["kind"] == "optimal":
        x, y = result["x"], result["dual"]
        assert len(x) == n and len(y) == m and all(xi >= 0 for xi in x)
        assert matvec(a, x) == b
        assert all(ay <= ci for ay, ci in zip(adjoint(y), c))
        assert dot(c, x) == dot(b, y) == result["value"]
    elif result["kind"] == "infeasible":
        p = result["farkas"]
        assert len(p) == m and all(api >= 0 for api in adjoint(p))
        assert dot(b, p) < 0
    else:
        assert result["kind"] == "unbounded"
        x, d = result["x0"], result["ray"]
        assert len(x) == len(d) == n and all(v >= 0 for v in x + d)
        assert matvec(a, x) == b and not any(matvec(a, d))
        assert dot(c, d) < 0


def feasibility_by_basis_enumeration(a, b):
    """Exponential Phase-I reference oracle, with exact Farkas certificates."""
    m, n = len(a), len(a[0])
    signs = [1 if bi >= 0 else -1 for bi in b]
    extended = [vec(row) + [F(signs[i] if i == j else 0) for j in range(m)]
                for i, row in enumerate(a)]
    costs = vec([0] * n + [1] * m)
    examined = 0
    for basis in combinations(range(n + m), m):
        examined += 1
        matrix = [[row[j] for j in basis] for row in extended]
        basic = solve_square(matrix, b)
        if basic is None or min(basic) < 0:
            continue
        point = [F(0)] * (n + m)
        for j, value in zip(basis, basic):
            point[j] = value
        value = dot(costs, point)
        if value == 0:
            assert matvec(a, point[:n]) == b
            return {"kind": "feasible", "x": point[:n], "bases_examined": examined}
        dual = solve_square(transpose(matrix), [costs[j] for j in basis])
        slack = sub(costs, matvec(transpose(extended), dual))
        if min(slack) >= 0:
            cert = [-yi for yi in dual]
            assert min(matvec(transpose(a), cert)) >= 0 and dot(b, cert) < 0
            return {"kind": "infeasible", "farkas": cert, "bases_examined": examined}
    raise AssertionError("Phase I is feasible and bounded, so an optimal basis exists")


def solve_with_feasibility_oracle(a, b, c, oracle):
    """Conditional two-call algorithm. No strongly polynomial oracle is supplied."""
    m, n = len(a), len(c)
    assert len(b) == m and all(len(row) == n for row in a)
    if m == 0:
        if any(ci < 0 for ci in c):
            j = next(j for j, ci in enumerate(c) if ci < 0)
            ray = vec([int(i == j) for i in range(n)])
            return {"kind": "unbounded", "x0": vec([0] * n), "ray": ray,
                    "ray_cost": dot(c, ray), "oracle_calls": 0}
        return {"kind": "optimal", "x": vec([0] * n), "dual": [],
                "slack": c[:], "value": F(0), "oracle_calls": 0}
    if n == 0:
        if any(b):
            j = next(j for j, bj in enumerate(b) if bj)
            p = vec([0] * m)
            p[j] = -1 / b[j]
            return {"kind": "infeasible", "farkas": p, "oracle_calls": 0}
        return {"kind": "optimal", "x": [], "dual": vec([0] * m),
                "slack": [], "value": F(0), "oracle_calls": 0}
    first = oracle(a, b)
    if first["kind"] == "infeasible":
        p = first["farkas"]
        assert min(matvec(transpose(a), p)) >= 0 and dot(b, p) < 0
        return {"kind": "infeasible", "farkas": p, "oracle_calls": 1}
    x0 = first["x"]
    assert min(x0) >= 0 and matvec(a, x0) == b
    # Variables are (x, s, y_plus, y_minus), all nonnegative.
    system = [vec(row) + vec([0] * (n + 2 * m)) for row in a]
    for j in range(n):
        col = [a[i][j] for i in range(m)]
        system.append(vec([0] * n + [int(i == j) for i in range(n)])
                      + col + [-v for v in col])
    system.append(c[:] + vec([0] * n) + [-v for v in b] + b[:])
    rhs = b[:] + c[:] + [F(0)]
    second = oracle(system, rhs)
    if second["kind"] == "feasible":
        point = second["x"]
        x, slack = point[:n], point[n:2 * n]
        dual = sub(point[2 * n:2 * n + m], point[2 * n + m:])
        assert matvec(a, x) == b and min(x) >= 0 and min(slack) >= 0
        assert sub(c, matvec(transpose(a), dual)) == slack
        assert dot(c, x) == dot(b, dual)
        return {"kind": "optimal", "x": x, "dual": dual, "slack": slack,
                "value": dot(c, x), "oracle_calls": 2}
    certificate = second["farkas"]
    u, v, alpha = certificate[:m], certificate[m:m + n], certificate[-1]
    assert min(matvec(transpose(system), certificate)) >= 0
    assert dot(rhs, certificate) < 0
    assert min(v) >= 0 and matvec(a, v) == [alpha * bi for bi in b]
    assert alpha <= 0
    direction = [vi - alpha * xi for vi, xi in zip(v, x0)]
    assert min(direction) >= 0 and not any(matvec(a, direction))
    assert dot(c, direction) < 0
    return {"kind": "unbounded", "x0": x0, "ray": direction,
            "ray_cost": dot(c, direction), "oracle_calls": 2,
            "joint_system_farkas": certificate, "alpha": alpha}


def solve_max_with_reference_oracle(a, b, c):
    """Map min/equality certificates back to max c*x, A*x<=b, x>=0."""
    m, n = len(a), len(c)
    equality = [vec(row) + [F(i == j) for j in range(m)] for i, row in enumerate(a)]
    result = solve_with_feasibility_oracle(equality, b, [-ci for ci in c] + vec([0] * m),
                                           feasibility_by_basis_enumeration)
    if result["kind"] == "optimal":
        x, y = result["x"][:n], [-yi for yi in result["dual"]]
        assert all(v >= 0 for v in x + y)
        assert all(ai <= bi for ai, bi in zip(matvec(a, x), b))
        assert all(ai >= ci for ai, ci in zip(matvec(transpose(a), y), c))
        assert dot(c, x) == dot(b, y)
        return {"kind": "optimal", "x": x, "y": y, "value": dot(c, x)}
    if result["kind"] == "infeasible":
        y = result["farkas"]
        assert all(v >= 0 for v in y + matvec(transpose(a), y)) and dot(b, y) < 0
        return {"kind": "infeasible", "y": y, "b_dot_y": dot(b, y)}
    x0, ray = result["x0"][:n], result["ray"][:n]
    assert all(v >= 0 for v in x0 + ray)
    assert all(ai <= bi for ai, bi in zip(matvec(a, x0), b))
    assert all(v <= 0 for v in matvec(a, ray)) and dot(c, ray) > 0
    return {"kind": "unbounded", "x0": x0, "ray": ray, "ray_value": dot(c, ray)}


def ratio_reduction_certificate(a, b):
    """Verify optimal primal/dual solutions of the reduced ratio problem.

    Matrix M=[A|b], cost=e_last, positive-part weights=0, negative-part
    weights=(infinity,...,infinity,1). This is NOT a ratio-oracle implementation.
    """
    solved = feasibility_by_basis_enumeration(a, b)
    m, n = len(a), len(a[0])
    extended = [row[:] + [bi] for row, bi in zip(a, b)]
    costs = vec([0] * n + [1])
    if solved["kind"] == "feasible":
        h = solved["x"] + [F(-1)]
        dual, lam = vec([0] * m), F(1)
    else:
        p = solved["farkas"]
        p = [pi / -dot(b, p) for pi in p]
        h, dual, lam = vec([0] * (n + 1)), [-pi for pi in p], F(0)
    slack = sub(costs, matvec(transpose(extended), dual))
    assert not any(matvec(extended, h)) and min(h[:-1]) >= 0 and h[-1] >= -1
    assert min(slack) >= 0 and slack[-1] <= lam
    assert dot(costs, h) == -lam
    if any(h):
        support = [i for i, hi in enumerate(h) if hi]
        assert len(kernel(extended, support)) == 1
    return {"original_kind": solved["kind"], "ratio_value": dot(costs, h),
            "h": h, "dual": dual, "lambda": lam, "slack": slack}


def all_circuits(a):
    """Exponential enumeration, for small-instance audits only."""
    m, n = len(a), len(a[0])
    result = []
    for size in range(1, min(m + 1, n) + 1):
        for support in combinations(range(n), size):
            hs = kernel(a, support)
            if len(hs) == 1 and all(hs[0][i] for i in support):
                result.append(normalize(hs[0]))
    return result


def directional_risks(a, delta):
    circuits = all_circuits(a)
    return [max((abs(dot(delta, g) / g[i]) for g in circuits if g[i]), default=F(0))
            for i in range(len(a[0]))]


def bounded_optima(a, b, c):
    """Enumerate all vertices and a dual optimal basis for a full-rank bounded LP."""
    m, n = len(a), len(a[0])
    points, best = [], None
    for basis in combinations(range(n), m):
        matrix = [[row[j] for j in basis] for row in a]
        basic = solve_square(matrix, b)
        if basic is None or min(basic) < 0:
            continue
        point = vec([0] * n)
        for j, value in zip(basis, basic):
            point[j] = value
        points.append(point)
        dual = solve_square(transpose(matrix), [c[j] for j in basis])
        slack = sub(c, matvec(transpose(a), dual))
        if min(slack) >= 0:
            best = {"x": point, "dual": dual, "slack": slack, "value": dot(c, point)}
    assert best is not None
    best["optimal_vertices"] = [x for x in points if dot(c, x) == best["value"]]
    return best


def margin_checks():
    family = []
    for M in [2, 10, 10**4, 10**16, 10**64]:
        a, b, old_c = [vec([1, F(1, M)])], vec([1]), vec([1, 0])
        old = bounded_optima(a, b, old_c)
        for theta in [F(1, 2), F(1), F(2)]:
            delta = vec([0, theta / M])
            new_c = [u + v for u, v in zip(old_c, delta)]
            new = bounded_optima(a, b, new_c)
            risk = directional_risks(a, delta)
            assert risk[0] == theta and old["slack"][0] == 1
            fixed = old["slack"][0] > risk[0]
            if fixed:
                assert all(x[0] == 0 for x in new["optimal_vertices"])
            if theta >= 1:
                assert any(x[0] == 1 for x in new["optimal_vertices"])
            family.append({"M": str(M), "theta": theta, "perturbation_norm": theta / M,
                           "old_slack_1": old["slack"][0], "risk_1": risk[0],
                           "new_value": new["value"], "certified_zero_1": fixed})
    rng = random.Random(20260909)
    fixed_count = 0
    for trial in range(40):
        n = 3 + trial % 4
        second = [F(i - n // 2) for i in range(n)]
        a = [vec([1] * n), second]
        witness = [F(rng.randrange(1, 8)) for _ in range(n)]
        b = matvec(a, witness)
        old_c = [F(rng.randrange(-10, 11), rng.randrange(1, 6)) for _ in range(n)]
        delta = [F(rng.randrange(-3, 4), 1000) for _ in range(n)]
        old = bounded_optima(a, b, old_c)
        new = bounded_optima(a, b, [u + v for u, v in zip(old_c, delta)])
        risks = directional_risks(a, delta)
        for i in range(n):
            if old["slack"][i] > risks[i]:
                assert all(x[i] == 0 for x in new["optimal_vertices"])
                fixed_count += 1
    # Every positive objective sublevel here contains a fully positive point,
    # although the optimal solution has its second and third coordinates zero.
    sublevels = []
    for exponent in [1, 10, 100, 1000]:
        gap = F(1, 2**exponent)
        x = vec([1 - gap / 2, gap / 4, gap / 4])
        assert min(x) > 0 and sum(x) == 1 and dot(vec([0, 1, 2]), x) < gap
        sublevels.append({"gap_denominator_bits": gap.denominator.bit_length(),
                          "all_coordinates_positive": True})
    return {"sharp_margin_family": family, "random_bounded_instances": 40,
            "certified_coordinates_checked": fixed_count, "strict_sublevels": sublevels}


def main():
    cases = [([vec([1, 1])], vec([1]), vec([1, 2]), "optimal"),
             ([vec([1, 1])], vec([-1]), vec([1, 2]), "infeasible"),
             ([vec([1, -1])], vec([1]), vec([-1, 0]), "unbounded"),
             ([vec([0, 0])], vec([1]), vec([0, 0]), "infeasible"),
             ([vec([0, 0])], vec([0]), vec([-1, 0]), "unbounded"),
             ([vec([1, 1])], vec([0]), vec([1, -1]), "optimal")]
    equality_results, ratio_results = [], []
    for a, b, c, expected in cases:
        r = solve_with_feasibility_oracle(a, b, c, feasibility_by_basis_enumeration)
        assert r["kind"] == expected
        verify_equality_certificate(a, b, c, r)
        equality_results.append(r)
        ratio_results.append(ratio_reduction_certificate(a, b))
    max_cases = [([vec([1, 2]), vec([2, 1])], vec([3, 3]), vec([3, 2])),
                 ([vec([1])], vec([-1]), vec([1])),
                 ([vec([-1])], vec([0]), vec([1]))]
    max_results = [solve_max_with_reference_oracle(*case) for case in max_cases]
    assert [r["kind"] for r in max_results] == ["optimal", "infeasible", "unbounded"]
    empty_cases = [([], [], vec([1, 2]), "optimal"),
                   ([], [], vec([-1, 2]), "unbounded"),
                   ([[]], vec([1]), [], "infeasible"),
                   ([[]], vec([0]), [], "optimal"),
                   ([], [], [], "optimal")]
    empty_results = []
    for a, b, c, kind in empty_cases:
        result = solve_with_feasibility_oracle(a, b, c, feasibility_by_basis_enumeration)
        assert result["kind"] == kind and result["oracle_calls"] == 0
        verify_equality_certificate(a, b, c, result)
        empty_results.append(result)
    output = {"reference_solver": "exponential basis enumeration; NOT strongly polynomial",
              "equality_certificate_cases": equality_results,
              "ratio_reduction_cases": ratio_results, "max_form_certificate_cases": max_results,
              "empty_dimension_cases": empty_results,
              "margin_checks": margin_checks()}
    print(json.dumps(output, indent=2, default=str))


if __name__ == "__main__":
    main()

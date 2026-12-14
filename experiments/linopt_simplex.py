"""Exponential simplex family for Wolfe's linopt insertion rule.

Exact rational audit, including an independent affine Wolfe implementation.
"""
from fractions import Fraction as F
from math import factorial
import argparse
import hashlib
import json
from pathlib import Path

from circuit_walk import bits, kernel, matvec, sub, vec
from dual_certificates import dot, solve_square, transpose
from projection_feasibility import nnls_feasibility


def instances(max_stage):
    points, closest, weights = [vec([1])], vec([1]), [F(1)]
    expected = [(0,)]
    for k in range(max_stage+1):
        if k:
            h, radius = F(1, 2**(3*k)), F(2**(3*k*k-k+1))
            old = closest
            points = [p+vec([0, 0, 0]) for p in points]
            points += [[v/2 for v in old]+[h, radius, h],
                       vec([0]*len(old))+[h, 4*radius, F(0)],
                       vec([0]*len(old))+[h, -4*radius, F(0)]]
            rho = h*h/(dot(old, old)+h*h)
            closest = [rho*v for v in old]+[(1-rho)*h, F(0), F(0)]
            w = F(1, 2**(100*k**4))
            weights += [w, F(2, 5)*w, F(2, 5)*w]
            p, r, s = range(len(points)-3, len(points))
            expected = expected+[tuple(sorted(expected[-1]+(p,))), (p,s), (r,s)]+[
                tuple(sorted(support+(r,s))) for support in expected]
        assert dot(closest, closest) == F(1, sum(64**j for j in range(k+1)))
        assert all(dot(p, closest) >= dot(closest, closest) for p in points)
        columns = [p+[F(1)] for p in points]
        assert not kernel(transpose(columns), tuple(range(len(columns))))
        yield k, points, closest, weights[:], expected[:]


def input_bounds(stage, points):
    denominator = 2*8**stage
    for j in range(stage):
        denominator *= sum(64**i for i in range(j+1))
    columns = [p+[F(1)] for p in points]
    assert all((denominator*v).denominator == 1 for col in columns for v in col)
    m, n = len(columns[0]), len(columns)
    height = max([F(1), F(denominator)]+[abs(denominator*v) for col in columns for v in col])
    rank = min(m, n)
    minor = factorial(rank)*(m*height*height)**rank
    gradient_denominator = denominator**2*minor
    assert gradient_denominator <= 2**(64*(stage+1)**3)
    return {"denominator": denominator, "height": height,
            "minor_bound": minor, "gradient_denominator_bound": gradient_denominator}


def simplex(stage, points, weights):
    data = input_bounds(stage, points)
    columns = [[w*v for v in p+[F(1)]] for w,p in zip(weights,points)]
    n, m = len(columns), len(columns[0])
    b = vec([0]*(m-1)+[1])
    radius = 2*(1+n*data['minor_bound']/min(weights))
    vertices = [[-v for v in b]]+[[radius*v-bi for v,bi in zip(col,b)] for col in columns]
    assert all(dot(p,p) > 1 for p in vertices[1:])
    data['truncation_radius'] = radius
    return vertices, columns, b, data


def wolfe(vertices, deletion='all', record=False):
    """Direct affine algorithm; no NNLS reduction is used to select or correct."""
    assert deletion in ('all', 'first', 'last')
    n = len(vertices)
    gram = [[dot(p,q) for q in vertices] for p in vertices]
    first = min(range(n), key=lambda j: (gram[j][j],j))
    coefficients, support = vec([int(j == first) for j in range(n)]), (first,)
    updates, projections, minor_cycles, zero_steps, peak = 0, 0, 0, 0, 1
    trace = []
    def project(indices):
        nonlocal projections, peak
        anchor, *rest = indices
        block = [[gram[i][j]-gram[i][anchor]-gram[anchor][j]+gram[anchor][anchor]
                  for j in rest] for i in rest]
        rhs = [gram[anchor][anchor]-gram[i][anchor] for i in rest]
        values = solve_square(block, rhs)
        assert values is not None
        out = vec([0]*n)
        out[anchor] = 1-sum(values, F(0))
        for i,value in zip(rest,values): out[i] = value
        projections += 1
        peak = max(peak, bits(out))
        return out
    def inner_products(coeff):
        return matvec(gram, coeff)
    while True:
        products = inner_products(coefficients)
        value = dot(coefficients, products)
        entering = min(range(n), key=lambda j: (products[j],j))
        if products[entering] >= value:
            break
        assert sum(v == products[entering] for v in products) == 1, 'unique insertion is part of the family claim'
        assert entering not in support
        before = support
        indices = tuple(sorted(support+(entering,)))
        warm, events = coefficients[:], []
        while True:
            projected = project(indices)
            if all(projected[i] > 0 for i in indices):
                coefficients, support = projected, indices
                break
            candidates = [i for i in indices if projected[i] <= 0]
            theta = min(warm[i]/(warm[i]-projected[i])
                        for i in candidates if warm[i] != projected[i]) if any(
                            warm[i] != projected[i] for i in candidates) else F(1)
            # Already-zero coordinates may be removed with no movement.
            if any(warm[i] == projected[i] == 0 for i in candidates): theta = F(0)
            assert 0 <= theta <= 1
            warm = [(1-theta)*x+theta*y for x,y in zip(warm,projected)]
            assert min(warm) >= 0 and sum(warm) == 1
            zeros = [i for i in indices if not warm[i]]
            assert zeros
            dropped = zeros if deletion == 'all' else [zeros[0] if deletion == 'first' else zeros[-1]]
            indices = tuple(i for i in indices if i not in dropped)
            minor_cycles += 1
            zero_steps += theta == 0
            peak = max(peak, bits(warm), bits([theta]))
            events.append({'dropped':dropped,'theta':theta})
            assert len(events) <= n
        after_value = dot(coefficients, inner_products(coefficients))
        assert after_value < value
        updates += 1
        if record:
            trace.append({'entering':entering,'support_before':before,'support_after':support,
                          'coefficients':coefficients[:],'squared_norm':after_value,'minor_events':events})
    point = matvec(transpose(vertices), coefficients)
    assert dot(point,point) == value
    assert all(dot(p,point) >= value for p in vertices)
    assert all(v >= 0 for v in coefficients) and sum(coefficients) == 1
    return {'major_cycles':updates,'minor_cycles':minor_cycles,'zero_minor_steps':zero_steps,
            'affine_projections':projections,'peak_observed_bits':peak,'coefficients':coefficients,
            'point':point,'squared_norm':value,'trace':trace,'initial_vertex':first}


def audit(max_stage=3):
    results = []
    for k,points,closest,weights,expected in instances(max_stage):
        vertices,columns,b,data = simplex(k,points,weights)
        baseline = nnls_feasibility(transpose(columns),b,'coordinate',True)
        assert baseline['major_cycles'] == 4*2**k-3
        assert [t['support_after'] for t in baseline['trace']] == expected
        a = dot(closest,closest)
        certificate = [v/(1+a) for v in closest]+[-a/(1+a)]
        assert baseline['farkas'] == certificate
        unscaled = nnls_feasibility(transpose([p+[F(1)] for p in points]),b,'coordinate')
        variants = []
        for deletion in ('all','first','last'):
            out = wolfe(vertices,deletion,True)
            assert out['initial_vertex'] == 0 and out['major_cycles'] == len(expected)
            assert [t['support_after'] for t in out['trace']] == [
                (0,)+tuple(j+1 for j in support) for support in expected]
            assert out['point'] == certificate
            for left,right in zip(baseline['trace'],out['trace']):
                lam = [v/data['truncation_radius'] for v in left['x_after']]
                assert right['coefficients'] == [1-sum(lam)]+lam
                assert right['coefficients'][0] > F(1,2)
            variants.append({'deletion':deletion, **{key:value for key,value in out.items()
                if key not in ('trace','coefficients','point')}})
        results.append({'stage':k,'ambient_dimension':len(vertices[0]),'simplex_dimension':len(vertices)-1,
                        'vertices':len(vertices),'expected_major_cycles':4*2**k-3,
                        'maximum_input_number_bits':max(bits(v) for v in vertices),
                        'truncation_radius_bits':bits([data['truncation_radius']]),
                        'NNLS_cycles':baseline['major_cycles'],'NNLS_reentries':baseline['reentries'],
                        'unscaled_coordinate_control_cycles':unscaled['major_cycles'],
                        'terminal_squared_norm':a/(1+a),'deletion_variants':variants,
                        'input_bounds_bits':{key:bits([v]) for key,v in data.items()},
                        'full_trace':out['trace'] if k <= 1 else None})
    root = Path(__file__).resolve().parent.parent
    reused = [root/'experiments/projection_feasibility.py']
    return {'scope':'exact simplex linopt runs for small stages',
            'cases':results,'evidence_reused':{str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest()
                                               for p in reused}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-stage', type=int, default=3)
    args = parser.parse_args()
    print(json.dumps(audit(args.max_stage),indent=2,default=str))

"""Exact direct-affine Wolfe runs from every input vertex.

The simplex construction of linopt_simplex.py is reused unchanged. This engine
allows arbitrary supplied initialization; it does not run NNLS for pricing
or correction. Counts and certificates are checked against separate formulas.
"""
from fractions import Fraction as F
from pathlib import Path
import argparse,hashlib,json,sys
from circuit_walk import bits,matvec,vec
from dual_certificates import dot,solve_square,transpose
from linopt_simplex import instances,simplex


def wolfe_start(vertices,first,gram,deletion='all',initial_state=None):
    n=len(vertices)
    coefficients=vec([int(j==first) for j in range(n)]);support=(first,)
    if initial_state is not None:
        coefficients,support=vec(initial_state[0]),tuple(initial_state[1])
        assert min(coefficients)>=0 and sum(coefficients)==1
        assert support==tuple(i for i,x in enumerate(coefficients) if x>0)
        products=matvec(gram,coefficients);value=dot(coefficients,products)
        assert all(products[i]==value for i in support)
    trace=[];peak=1
    while True:
        products=matvec(gram,coefficients);value=dot(coefficients,products)
        entering=min(range(n),key=lambda j:(products[j],j))
        if products[entering]>=value:break
        assert sum(v==products[entering] for v in products)==1
        before=support;indices=tuple(sorted(support+(entering,)))
        warm=coefficients[:];events=[]
        while True:
            anchor,*rest=indices
            block=[[gram[i][j]-gram[i][anchor]-gram[anchor][j]+gram[anchor][anchor]
                    for j in rest] for i in rest]
            rhs=[gram[anchor][anchor]-gram[i][anchor] for i in rest]
            values=solve_square(block,rhs);assert values is not None
            projected=vec([0]*n);projected[anchor]=1-sum(values,F(0))
            for i,x in zip(rest,values):projected[i]=x
            peak=max(peak,bits(projected))
            if all(projected[i]>0 for i in indices):
                coefficients,support=projected,indices;break
            candidates=[i for i in indices if projected[i]<=0]
            proper=[warm[i]/(warm[i]-projected[i]) for i in candidates if warm[i]!=projected[i]]
            theta=min(proper) if proper else F(1)
            if any(warm[i]==projected[i]==0 for i in candidates):theta=F(0)
            assert 0<=theta<=1
            warm=[(1-theta)*x+theta*y for x,y in zip(warm,projected)]
            assert min(warm)>=0 and sum(warm)==1
            zero=[i for i in indices if not warm[i]];assert zero
            dropped=zero if deletion=='all' else [zero[0] if deletion=='first' else zero[-1]]
            indices=tuple(i for i in indices if i not in dropped)
            events.append({'dropped':dropped,'theta':theta})
            peak=max(peak,bits(warm),bits([theta]))
            assert len(events)<=n
        new_value=dot(coefficients,matvec(gram,coefficients));assert new_value<value
        trace.append({'entering':entering,'support_before':before,'support_after':support,
                      'coefficients':coefficients[:],'value':new_value,'minor_events':events})
    point=matvec(transpose(vertices),coefficients)
    assert dot(point,point)==value and all(dot(v,point)>=value for v in vertices)
    assert min(coefficients)>=0 and sum(coefficients)==1
    return {'major_cycles':len(trace),'trace':trace,'point':point,'coefficients':coefficients,
            'value':value,'peak_observed_bits':peak,
            'minor_cycles':sum(len(t['minor_events']) for t in trace)}


def prediction(k,start):
    if start<2:return 4*2**k-3
    stage=(start+1)//3
    kind=('p','r','s')[(start-2)%3]
    return 4*2**k-2**(stage+1)-(kind!='p')


def audit(max_stage,tie_stage):
    cases=[]
    for k,points,closest,weights,expected in instances(max_stage):
        vertices,columns,b,data=simplex(k,points,weights)
        gram=[[dot(p,q) for q in vertices] for p in vertices]
        optimum=[v/(1+dot(closest,closest)) for v in closest]+[-dot(closest,closest)/(1+dot(closest,closest))]
        variants=['all','first','last'] if k<=tie_stage else ['all']
        runs=[]
        for start in range(len(vertices)):
            for deletion in variants:
                result=wolfe_start(vertices,start,gram,deletion)
                assert result['major_cycles']==prediction(k,start)
                assert result['point']==optimum
                anchor_step=next((i+1 for i,t in enumerate(result['trace']) if 0 in t['support_after']),0)
                if start==0:anchor_step=0
                assert all(0 in t['support_after'] for t in result['trace'][anchor_step:])
                # All completed states after anchor acquisition have its positive margin.
                assert all(t['coefficients'][0]>F(1,2) for t in result['trace'] if 0 in t['support_after'])
                runs.append({'start':start,'deletion':deletion,'updates':result['major_cycles'],
                             'anchor_acquired_at':anchor_step,'minor_cycles':result['minor_cycles'],
                             'peak_observed_bits':result['peak_observed_bits'],
                             'entering':[t['entering'] for t in result['trace']],
                             'completed_supports':[t['support_after'] for t in result['trace']],
                             'initial_transition':result['trace'][:min(anchor_step+1,4)] if k<=1 else None})
                print('All-start Wolfe: stage',k,'start',start,'deletion',deletion,
                      'updates',result['major_cycles'],file=sys.stderr,flush=True)
        cases.append({'stage':k,'vertices':len(vertices),'runs':runs,
                      'minimum_updates':min(v['updates'] for v in runs),
                      'expected_minimum':1 if k==0 else 2**(k+1)-1,
                      'all_terminal_certificates_match':True,'all_insertions_unique':True})
    paths=['experiments/linopt_all_starts.py','experiments/linopt_simplex.py',
           'experiments/dual_certificates.py','experiments/circuit_walk.py']
    return {'scope':'completed direct affine Wolfe runs from every supplied vertex; exact independent count formulas',
            'cases':cases,'provenance':[{'file':p,'sha256':hashlib.sha256(Path(p).read_bytes()).hexdigest()} for p in paths]}


if __name__=='__main__':
    sys.set_int_max_str_digits(0)
    parser=argparse.ArgumentParser();parser.add_argument('--max-stage',type=int,default=3)
    parser.add_argument('--tie-stage',type=int,default=2)
    args=parser.parse_args();print(json.dumps(audit(args.max_stage,args.tie_stage),indent=2,default=str))

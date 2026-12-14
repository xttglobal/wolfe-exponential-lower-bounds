"""Independent symbolic checks of the three-vertex initialization analysis."""
from pathlib import Path
import hashlib,json
import sympy as s


def audit():
    a,H,M,K,beta,zeta=s.symbols('a H M K beta zeta',positive=True)
    lam=s.Rational(5,2);checks=[]
    def identity(name,left,right):
        assert s.factor(left-right)==0;checks.append(name)
    pp=lam**2*K**2*(1+a/4+2*H+M**2)-2*lam*K+1
    ss=K**2*(1+H+16*M**2)-2*K+1
    ps=lam*K**2*(1+H-4*M**2)-(lam+1)*K+1
    pr=lam*K**2*(1+H+4*M**2)-(lam+1)*K+1
    rs=K**2*(1+H-16*M**2)-2*K+1
    denominator=pp+ss-2*ps
    D=136*H+676*M**2+25*a+36
    identity('p-s projection denominator',denominator,K*K*D/16)
    theta=(ss-ps)/denominator
    relative=theta*(pr-(1-lam*K))+(1-theta)*(rs-(1-K))
    Z=25*a+100*H
    N=M*M*(K*(100-400*a-1500*H)-52)+Z*(K*(1+H)-1)
    identity('r minus anchor price at p-s projection',relative,K*N/D)
    identity('r beats p from s',rs-ps,K*(K*(-s.Rational(3,2)*(1+H)-6*M*M)+s.Rational(3,2)))
    objective=K*K*(lam*lam*(a/4+H)*beta*beta+H*(1+(lam-1)*beta)**2
                   +M*M*(lam*beta+4*zeta)**2)+(K*(1+(lam-1)*beta)-1)**2
    identity('oscillation minimizer',s.diff(objective,zeta).subs(zeta,-lam*beta/4),0)
    reduced=objective.subs(zeta,-lam*beta/4)
    identity('positive derivative at p coefficient zero',s.diff(reduced,beta).subs(beta,0)/2,
             (lam-1)*K*(K*(1+H)-1))
    identity('strict reduced curvature',s.diff(reduced,beta,2)/2,
             K*K*(lam*lam*(a/4+H)+(lam-1)**2*(1+H)))
    rcoef=(1-beta-lam*beta/4)/2;scoef=(1-beta+lam*beta/4)/2
    identity('triple coefficient sum',beta+rcoef+scoef,1)
    identity('triple oscillation cancellation',lam*beta+4*rcoef-4*scoef,0)
    stage1=s.Poly(N.subs({a:1,H:s.Rational(1,64),M:8}),K)
    assert all(v<0 for v in stage1.all_coeffs())
    later_margin=100-s.Rational(400,65)-s.Rational(1500,4096)-93
    assert later_margin>0
    data={'identities':checks,'identity_count':len(checks),
          'stage_one_price_polynomial_coefficients':list(stage1.all_coeffs()),
          'later_stage_coefficient_margin_above_93':later_margin,
          'scope':'all-parameter identities and rational sign margins; no sampled floating-point sign inference',
          'provenance':[{'file':'experiments/linopt_all_starts_symbolic.py',
                         'sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}]}
    return data


if __name__=='__main__':print(json.dumps(audit(),indent=2,default=str))

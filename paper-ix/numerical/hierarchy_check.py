"""Exact positive radial perturbations matching six or eight Gaussian moments.

Standalone Python 3.9+. Run beside hierarchy_protocol.md to regenerate
hierarchy_check.json. Fractions govern every sign; decimal endpoints aid display.
"""
from fractions import Fraction as Q
from math import factorial
import json
from pathlib import Path

KAPPA = Q(1, 2**24)
WIDTH = Q(1, 32)
A0 = Q(1, 2)
# Alternating exponential series for exp(-1).
E_HI = sum(Q((-1)**i,factorial(i)) for i in range(45))
E_LO = E_HI - Q(1,factorial(45))

def average_power(c,w,j):
    """Moment of the uniform probability law on [c-w,c+w]."""
    return ((c+w)**(j+1)-(c-w)**(j+1))/(2*w*(j+1))

def solve(A,b):
    M=[list(row)+[r] for row,r in zip(A,b)]
    for i in range(len(b)):
        k=next(j for j in range(i,len(b)) if M[j][i])
        M[i],M[k]=M[k],M[i]
        v=M[i][i]
        M[i]=[a/v for a in M[i]]
        for j in range(len(b)):
            if i!=j:
                t=M[j][i]
                M[j]=[a-t*v for a,v in zip(M[j],M[i])]
    return [row[-1] for row in M]

def limit_interval(m):
    partial=sum(Q(1,2**j*factorial(j)) for j in range(m+1))
    ehalf=sum(Q(1, 2**j*factorial(j)) for j in range(45))
    # P_d(a0,2) minus its Taylor polynomial at 1, with gaussian OU multiplier.
    return E_LO**2*(ehalf-partial), E_HI**2*(ehalf+Q(2,2**45*factorial(45))-partial)

def case(m,root):
    d=root**2
    p=KAPPA / root**m
    u0=(A0-1)*root
    centres=[Q(2*i,m)-1 for i in range(m+1)]
    assert min(b-a for a,b in zip(centres,centres[1:]))>2*WIDTH
    M=[[average_power(c,WIDTH,j) for c in centres] for j in range(m+1)]
    c=solve(M,[p*u0**j for j in range(m+1)])
    moment_error=[p*u0**j-sum(x*y for x,y in zip(row,c)) for j,row in enumerate(M)]
    assert moment_error == [0]*(m+1)

    # On |u|<=33/32, d>=256: the Gamma/Stirling normalization at zero is >1/5.
    # g(u)/g(0) >= exp(-|u|/sqrt(d)-u²/2)>1/e>1/3
    # since log(1+y)>=y-y² for |y|<=1/8. Thus initial density >=1/15.
    umax=max(abs(x) for x in centres)+WIDTH
    assert umax/root<Q(1,8) and umax/root+umax**2/2<1
    pert_bound=max(map(abs,c))/(2*WIDTH) # disjoint supports
    radial_floor=Q(1,15)-pert_bound
    assert radial_floor>Q(1,30)
    # All affected sphere coordinate marginals are globally bounded by 6 G:
    # beta density ratio <= sqrt(2)*exp((d*a-d+3)_+²/(4(d-3))) < 2e <6.
    assert (3+umax*root)**2<4*(d-3) and (d*(A0-1)+3)<0
    totalmass=p+sum(map(abs,c))
    shape_bound=6*totalmass
    curvature=1-2*shape_bound/(1-shape_bound)
    assert shape_bound<Q(1,200) and curvature>Q(99,100)

    def moment(j):
        return p*A0**j-sum(x*average_power(1+a/root,WIDTH/root,j) for x,a in zip(c,centres))
    assert all(moment(j)==0 for j in range(m+1))
    assert moment(m+1)!=0

    def phi(K):
        # Characteristic gap / exp(-1) at t=2 after OU rho=1/2.
        # sphere projected cosine transform is sum (-a)^j/j! * beta_ratio_j.
        value=Q(0)
        prefactor=Q(1)
        for j in range(K+1):
            value+=prefactor*moment(j)
            prefactor*=-Q(d,(j+1)*(d+2*j))
        amax=1+umax/root
        # Since amax/(K+2)<1/2, absolute tail <=2 times first loose bound.
        remainder=2*totalmass*amax**(K+1)/factorial(K+1)
        assert amax/(K+2)<Q(1,2)
        assert value>remainder
        return E_LO*(value-remainder),E_HI*(value+remainder)
    low32,high32=phi(32)
    low,high=phi(48)
    assert low32<=low<high<=high32
    lo,hi=low*root**m/KAPPA,high*root**m/KAPPA
    llim,ulim=limit_interval(m)
    ratio_min,ratio_max=lo/ulim,hi/llim
    if root==256:
        assert ratio_min>Q(1,2) and ratio_max<2
    return dict(m=m,d=d,centres=list(map(str,centres)),u_penalty=list(map(str,c)),
                u_residuals=list(map(str,moment_error)),first_unmatched_A_moment=str(moment(m+1)),
                A_atom_mass=str(p),radial_density_floor_on_modified_interval=str(radial_floor),
                curvature_lower=str(curvature),relative_density_error_bound=str(shape_bound),
                scaled_gap_interval=list(map(str,[lo,hi])),
                scaled_gap_approx=float(lo),ratio_to_limit_approx=float(ratio_min),
                limit_approx=float(llim),orders_checked=[32,48])
if __name__=='__main__':
    rows=[case(m,n) for m in (3,4) for n in (16,32,64,128,256)]
    out=dict(kappa=str(KAPPA),gaussian_control_gap=0,frequency=2,OU_variance_share='1/2',
             univariate_gaussian='N(0,1)',alpha0=str(A0),bump_width=str(WIDTH),
             acceptance="Exact decisions per hierarchy_protocol.md; Taylor orders 32 and 48; no radius grid",
             cases=rows)
    Path(__file__).with_name('hierarchy_check.json').write_text(json.dumps(out,indent=2)+'\n')
    print([(row['m'],row['d'],round(row['ratio_to_limit_approx'],7)) for row in rows])

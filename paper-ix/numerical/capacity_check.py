"""Finite controls for the four-moment spherical mixture after OU smoothing.

Standard Gaussian reference; rho=1/2 in X_smooth=sqrt(rho)X+sqrt(1-rho)Z.
At fixed t=2 this program encloses the Fourier gap using rational partial sums,
and checks the predicted 1/d order without using floating-point decisions.
"""
from fractions import Fraction as F
from pathlib import Path
import json

def enclosed(z, d=None):
    # Alternating Taylor series with consecutive decreasing terms after k>=2.
    total = F(1)
    term = F(1)
    for k in range(1, 34):
        term *= -z / k
        if d is not None:
            term *= F(d, d+2*(k-1))
        total += term
        if k==32:
            upper = total
    assert 0 < total < upper
    return total, upper

def verify(d):
    a, b = F(1,2), 1 + F(4,d)
    p = F(8, d+8)
    assert p*a + (1-p)*b == 1
    assert p*a*a + (1-p)*b*b == 1+F(2,d)
    assert F(3*d,d+2)*(p*a*a+(1-p)*b*b)==3
    la,ua=enclosed(a,d)
    lb,ub=enclosed(b,d)
    le,ue=enclosed(F(1))
    # mixture with auxiliary small theta=1/1000, chosen before calculation.
    gl=p*la+(1-p)*lb-ue
    gu=p*ua+(1-p)*ub-le
    assert gl>0
    lo,hi=d*le*gl/1000,d*ue*gu/1000
    assert lo>F(1,100000) and hi<F(1,10000)
    return dict(d=d,scaled_CF_gap_interval=[str(lo),str(hi)],
                scaled_CF_gap_decimal=[float(lo),float(hi)],
                scaled_TV_lower=str(lo/2))

if __name__=='__main__':
    cases=[verify(d) for d in (32,64,128,256,512,1024,2048,4096)]
    data=dict(reference="N(0,1)",observation_frequency=2,family="(1-0.001)*G + 0.001*OU_{rho=1/2}(projection of two spherical shells with normalized squared radius A)",
              A="a=1/2, b=1+4/d; P(A=a)=8/(d+8)",moment_controls="variance=1 and fourth=3",
              precision="exact rational, alternating partials at 32,33",preregistered_threshold="1e-5 < d*characteristic-gap(t=2) < 1e-4 for d=32,...,4096 doubling",cases=cases)
    path=Path(__file__).parent/'capacity_check.json'
    path.write_text(json.dumps(data,indent=2)+'\n')
    print([(x['d'],x['scaled_CF_gap_decimal'][0]) for x in cases])

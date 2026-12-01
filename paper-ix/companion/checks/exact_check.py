"""Exact rational checks for the Gaussian finite-difference construction."""
from fractions import Fraction as Q
import json

def coefficients(m):
    p = [Q(1)]
    for j in range(m):
        out = [Q(0)] * (len(p) + 1)
        for i, value in enumerate(p):
            out[i] += value
            out[i+1] -= value / 4**j
        p = out
    return p

def check(d, m):
    p = coefficients(m)
    def value(z):
        return sum(c*z**i for i, c in enumerate(p))
    for j in range(m):
        assert value(4**j) == 0
    assert value(4**m) != 0
    A = 2/value(Q(1, 2**(d+1)))
    bits = m+1
    while True:
        delta = Q(1,2**bits)
        s = [1/(delta * 2**i) for i in range(m+1)]
        c = [-A*delta**(d+1)*v for v in p]
        envelope = lambda k: sum(abs(b)*t**k for b,t in zip(c,s))
        admit = 1-envelope(d)
        floor = 1-envelope(1)
        if floor > 0 and admit > 0 and 6*envelope(3) < floor:
            break
        bits += 1
    assert min(s) >= 1
    negative = 1+sum(b*t**(d+1) for b,t in zip(c,s))
    assert negative == -1
    for j in range(m):
        assert sum(b/t**(2*j) for b,t in zip(c,s)) == 0
    assert sum(b/t**(2*m) for b,t in zip(c,s)) != 0
    assert not 1 + sum(0*t**(d+1) for t in s) < 0
    return dict(D=d,m=m,delta_bits=bits,moments_through=2*m-1,
                admission_lower=str(admit),next_origin=str(negative),
                relative_density_lower=str(floor),log_curvature_upper=str(-2+6*envelope(3)/floor))

if __name__ == "__main__":
    results = [check(d,m) for d in (3,4,5,9,10,20) for m in (1,2,4,8,12)]
    print(json.dumps(results, indent=2))

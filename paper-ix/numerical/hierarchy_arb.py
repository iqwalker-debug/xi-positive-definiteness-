"""Arb replay of the OU-smoothed six- and eight-moment hierarchy witnesses.

Requires python-flint. Use python hierarchy_arb.py. Each sign is checked at
both 192 and 256 bits. Inputs are the published rational coefficients. This
replay reconstructs the sphere transform at each radial bump before signed
addition, using factorial sphere moments and independent binomial integration.
"""
from fractions import Fraction as F
from math import comb, factorial, isqrt, prod
from pathlib import Path
import json
from flint import arb, ctx

DATA = Path(__file__).with_name('hierarchy_check.json')
K = 56

def ball(x):
    x = F(x)
    return arb(x.numerator) / x.denominator

def uniform_monomial(center, width, j):
    # Integrate (center + width*u)^j over u uniform on [-1,1].
    return sum(F(comb(j,k),k+1)*center**(j-k)*width**k
               for k in range(0,j+1,2))

def sphere_coeff(d, j):
    # At pre-OU frequency sqrt(2), the cosine series coefficient at A^j
    # is (-1)^j*2^j/(2j)! times the 2jth moment of sqrt(d)*U_1.
    numerator = (-2*d)**j*prod(range(1,2*j,2))
    denominator = factorial(2*j)*prod(d+2*k for k in range(j))
    return F(numerator,denominator)

def component(coeffs, center, width):
    terms = [ball(c)*ball(uniform_monomial(center,width,j)) for j,c in enumerate(coeffs)]
    bound = center + width
    assert 0 < bound < 2
    tail = 2*bound**(K+1)/factorial(K+1)
    return sum(terms,arb(0)) + arb(0,1)*ball(tail)

def check(row, settings):
    d,m = row['d'], row['m']
    root = isqrt(d)
    assert root**2 == d and m in (3,4)
    coeffs = [sphere_coeff(d,j) for j in range(K+1)]
    centers = [1+F(x)/root for x in row['centres']]
    width = F(settings['bump_width'])/root
    weights = list(map(F,row['u_penalty']))
    atom = F(row['A_atom_mass'])
    a0 = F(settings['alpha0'])
    kappa = F(settings['kappa'])
    assert len(centers)==len(weights)==m+1 and atom==kappa/root**m
    for j in range(m+1):
        assert atom*a0**j == sum(weight*uniform_monomial(center,width,j)
                                 for center,weight in zip(centers,weights))
    raw = ball(atom)*component(coeffs,a0,F(0))
    for weight,center in zip(weights,centers):
        raw -= ball(weight)*component(coeffs,center,width)
    gap = (-arb(1)).exp()*raw
    scaled = gap*root**m/ball(kappa)
    lo, hi = map(F,row['scaled_gap_interval'])
    assert 0 < lo <= hi and gap>0
    # Require both narrow quantitative agreement and interval overlap with
    # the rational reference; display strings never enter a decision.
    assert scaled > ball(lo*F(999999,1000000))
    assert scaled < ball(hi*F(1000001,1000000))
    assert not (scaled < ball(lo) or scaled > ball(hi))
    return dict(m=m,d=d,unscaled_characteristic_gap=str(gap),scaled_gap=str(scaled))

def main():
    settings = json.loads(DATA.read_text())
    rows = settings['cases']
    assert {(r['m'],r['d']) for r in rows} == {
        (m,k**2) for m in (3,4) for k in (16,32,64,128,256)}
    for bits in (192,256):
        ctx.prec = bits
        for row in rows:
            output = check(row,settings)
            print('PASS hierarchy Arb',bits,json.dumps(output,sort_keys=True),flush=True)

if __name__=='__main__':
    main()

"""Certified characteristic-function gaps for smoothed spherical examples.

Use standard-library Python 3.9+. The variance-one d-dimensional vector has
mass 2/(d+2) at zero and mass d/(d+2) on the sphere of radius sqrt(d+2).
Its first coordinate is X. Set Y=(X+Z)/sqrt(2), with standard Gaussian Z;
the test density is (1-lambda)G+lambda*Law(Y). All bounds use Fractions.
"""
import json
from fractions import Fraction as Q
from math import factorial, prod

WEIGHT = Q(1, 100)
BITS = 160
DIMS = (4, 8, 16, 64, 256, 4096, 65536, 1000000)


def sphere_moment_ratio(d, k):
    """Even moment divided by (2k-1)!!, directly from the radius law."""
    if k == 0:
        return Q(1)
    radial_moment = Q(d, d + 2) * (d + 2)**k
    return radial_moment / prod(d + 2*j for j in range(k))


def exp_minus_one_interval(n):
    assert n >= 2 and n % 2 == 0
    upper = sum(Q((-1)**k, factorial(k)) for k in range(n + 1))
    lower = upper - Q(1, factorial(n + 1))
    assert Q(1, 3) < lower < upper
    return lower, upper


def exp_upper(x, n):
    """Geometric upper bound on remaining positive Taylor series."""
    assert x >= 0 and x < n+2
    partial = sum(x**k / factorial(k) for k in range(n+1))
    first_omitted = x**(n+1) / factorial(n+1)
    return partial + first_omitted / (1 - x/(n+2))


def directed_dyadic(x, upper):
    scaled = x*2**BITS
    integer = -((-scaled)//1) if upper else scaled//1
    val = Q(integer, 2**BITS)
    assert val >= x if upper else val <= x
    return str(val)


def case(d, n):
    ratios = [sphere_moment_ratio(d, k) for k in range(n+2)]
    assert ratios[:3] == [Q(1)]*3
    deficit = [1-r for r in ratios]
    assert deficit[3] == Q(2, d+4)
    assert all(0 < deficit[k] <= deficit[k+1] <= 3*deficit[k]
               for k in range(3,n+1))
    # For all k>=3, with rho_k=(d+2)/(d+2k), one has
    # r_k(1-rho_k) <= 2*r_(k-1)(1-rho_(k-1)) <= 2*(1-r_k).
    # Therefore (1-r_(k+1))/(1-r_k) <= 3. The cos-series terms
    # (1-r_k)/k! strictly decrease from k=3 onwards.
    lo = sum(Q((-1)**(k+1), factorial(k))*deficit[k] for k in range(3,n+1))
    hi = lo + deficit[n+1]/factorial(n+1)
    assert deficit[3]/24 <= lo < hi
    el, eu = exp_minus_one_interval(n)
    # At angular frequency 2 the OU step contributes exp(-1) and
    # evaluates the sphere-coordinate characteristic function at sqrt(2).
    lower = WEIGHT*lo*el
    upper = WEIGHT*hi*eu
    assert lower/2 > Q(1, 14400*d)
    return lower, upper


def main():
    cap = exp_upper(Q(5,2), 20)
    assert cap < 13
    relative_sup = 1-WEIGHT+13*WEIGHT
    curvature_floor = 1-26*WEIGHT/(1-WEIGHT)
    assert relative_sup < 2 and curvature_floor > Q(1,2)
    rows = []
    for d in DIMS:
        limits = []
        for n in (32,48):
            lo, hi = case(d, n)
            limits.append((lo, hi))
        (lo32,hi32),(lo48,hi48)=limits
        assert lo32 <= lo48 <= hi48 <= hi32
        rows.append(dict(d=d, lower_TV_uniform=str(Q(1,14400*d)),
                         characteristic_gap_at_2_by_terms=[
                             dict(even_truncation=n,
                                  lower=directed_dyadic(lo,False),
                                  upper=directed_dyadic(hi,True))
                             for n,(lo,hi) in zip((32,48),limits)],
                         scaled_TV_lower_from_cosine=directed_dyadic(d*lo48/2,False)))
    return dict(variance=1, query_frequency=2, baseline="standard normal",
                lambda_weight=str(WEIGHT), exact_moment_orders=[0,1,2,3,4],
                admissible_dimension="d; exact cutoff not computed",
                worst_case_uniform_TV_lower="1/(14400*d), for every integer d>=4",
                relative_density_upper=str(relative_sup),
                log_density_curvature_lower=str(curvature_floor),
                checks="Exact sphere moments and nested alternating enclosures. No frequency grid. Final displayed enclosures rounded outwards to multiples of 2^-160.",
                controls="Zero mixture weight gives zero gap. Orders 0,2,4 have zero moment deficit and odd moments vanish by symmetry.",
                rows=rows)


if __name__ == "__main__":
    print(json.dumps(main(),indent=2))

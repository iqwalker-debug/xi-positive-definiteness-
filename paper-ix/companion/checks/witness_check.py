"""Exact witness-size bounds for the D=9, m=12 signed Gaussian construction.

Run with Python 3.9+. The independent point law for an upper bound is
N(0,T^2 I_10). A negative expected all-ones quadratic form proves existence
of some finite witness without supplying explicit point coordinates.
"""
import json
from fractions import Fraction as F

from exact_check import coefficients

D = 9
MOMENTS = 12
# t=T/S; exact dyadic-rational search. This reports the best bound on this grid.
T_GRID = [F(i, 32) for i in range(1, 257)]


def floor(x):
    return x.numerator // x.denominator


def case(bits, poly, amp):
    S = 2**bits
    scales = [F(S, 2**i) for i in range(len(poly))]
    c = [-amp * b / S**10 for b in poly]
    negative_mass = -sum(x for x in c if x < 0)
    assert negative_mass > 0 and 1 + sum(c) == 1
    assert all(s >= 1 for s in scales)
    assert 1 + sum(x*s**10 for x, s in zip(c, scales)) == -1
    # m is the number of test points. m<=1/negative_mass implies every Gram PSD.
    n_min_lower = floor(1/negative_mass) + 1
    assert 1-(n_min_lower-1)*negative_mass >= 0
    assert 1-n_min_lower*negative_mass < 0

    def scaled_mean(t):
        # S^10 times the pair expectation for independent X,Y; both terms exact.
        baseline = (F(1, S*S) + t*t)**-5
        correction = -amp*sum(b/(1+4**i*t*t)**5 for i, b in enumerate(poly))
        return baseline+correction

    values = [scaled_mean(t) for t in T_GRID]
    neg = [i for i, val in enumerate(values) if val < 0]
    assert neg
    best = min(neg, key=lambda i: values[i])
    t = T_GRID[best]
    T = t*S
    pair = values[best] / S**10
    # Independent direct formula using the original signed Gaussian weights.
    direct = (1+T*T)**-5 + sum(x/(1+(T/s)**2)**5 for x, s in zip(c, scales))
    assert pair == direct < 0
    assert scaled_mean(F(0)) == S**10
    # E[Q_n] = [1+(n-1)pair]/n; diagonal K(0)=1.
    n_min_upper = floor(1 - 1/pair) + 1
    assert 1+(n_min_upper-1)*pair < 0 <= 1+(n_min_upper-2)*pair
    assert n_min_lower <= n_min_upper

    return dict(bits=bits, S=S, negative_mass=str(negative_mass),
                n_min_lower=n_min_lower, n_min_upper=n_min_upper,
                first_negative_t=str(T_GRID[neg[0]]),
                minimum_pair_on_grid_t=str(t), best_T=str(T),
                negative_grid_count=len(neg), negative_grid_indices=[i+1 for i in neg],
                minimum_pair=str(pair), scaled_minimum_pair=str(values[best]),
                lower_over_S10=str(F(n_min_lower,S**10)),
                upper_over_S10=str(F(n_min_upper,S**10)))


def main():
    p = coefficients(MOMENTS)
    amp = 2/sum(b*F(1, 2**10)**i for i, b in enumerate(p))
    negconst = amp*sum(b for b in p if b>0)
    # Uniform in S: S^10 I(t) < t^-10-A sum_i b_i/(1+t^2*4^i)^5.
    # Choose the best asymptotic constant on the declared finite grid.
    def margin(t):
        return amp*sum(b/(1+t*t*4**i)**5 for i,b in enumerate(p))-t**-10
    t_uniform = max(T_GRID, key=margin)
    gamma = margin(t_uniform)
    assert gamma > F(1, 298819)
    cases = [case(bits,p,amp) for bits in range(13,19)]
    for r in cases:
        S = r["S"]
        assert r["n_min_lower"] == floor(S**10/negconst)+1
        assert r["n_min_upper"] <= floor(1+S**10/gamma)+1
    return dict(d=9, exclusion_d=10, m=12,
                quadratic_test="all equal coefficients 1/n; n independent N(0,T^2 I_10) points",
                search="t=T/S from 1/32 to 8 in steps of 1/32; exact arithmetic; threshold pair<0; no integration or truncation",
                lower_bound_reason="Gaussian Gram domination K_s <= n K_1 in Loewner order for s>=1",
                universal_lower_constant=str(1/negconst),
                universal_upper_gamma=str(gamma), uniform_t=str(t_uniform),
                controls="zero perturbation has positive pair mean and origin ratio +1; at T=0 actual pair=1",
                cases=cases)


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))

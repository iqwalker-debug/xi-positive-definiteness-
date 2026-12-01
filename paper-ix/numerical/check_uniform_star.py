"""Exact rational interval certificate for the shared star and one probe.

Use the variance-one convention. The input law is the equal mixture of the
uniform laws on [-a,a] and [-b,b] with a²=3−sqrt(6), b²=3+sqrt(6).
Only five kernel ordinates enter the fixed quadratic form. Probability
normalization, variance and fourth moment are checked from exact moments.
Run with Python 3.9 or later; the script has no third-party dependencies.
"""
from fractions import Fraction as Q
from math import factorial
import json

H2 = Q(1, 16)  # h = 1/4
D = 64  # the probe adds one orthogonal coordinate
J = 109
T = Q(1, 128)
ORDER = 48


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = self.lo if hi is None else Q(hi)
        assert self.lo <= self.hi

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        products = [x*y for x in (self.lo, self.hi)
                    for y in (other.lo, other.hi)]
        return Interval(min(products), max(products))

    def __truediv__(self, other):
        assert not other.lo <= 0 <= other.hi
        return self * Interval(1/other.hi, 1/other.lo)

    def enclosure(self, digits=21):
        # Output endpoints are exact fractions with denominator 10^digits.
        scale = 10**digits
        return {'lower': str(Q(self.lo*scale//1, scale)),
                'upper': str(Q(-((-self.hi*scale)//1), scale))}


m = [1, 3]  # m_k = ((a²)^k + (b²)^k)/2
for _ in range(2, ORDER + 2):
    m.append(6*m[-1] - 3*m[-2])


def uniform_cf(s2):
    """Enclose E cos(sX); m_k/(2k+1) is E X^(2k)."""
    center = sum((-1)**k*m[k]*s2**k/factorial(2*k+1)
                 for k in range(ORDER+1))
    # The degree-(2*ORDER+1) Taylor polynomial has zero odd terms.
    error = m[ORDER+1]*s2**(ORDER+1)/factorial(2*ORDER+3)
    return Interval(center-error, center+error)


def gaussian_cf(s2):
    """Enclose exp(-s²/2), bounding the Taylor remainder on [0,s²/2]."""
    y = s2 / 2
    center = sum((-y)**k/factorial(k) for k in range(ORDER+1))
    error = y**(ORDER+1)/factorial(ORDER+1)
    return Interval(center-error, center+error)


def quadratic(profile, b0):
    """Coefficients 1/(2d) on the star, -b0 at 0 and -t at the probe."""
    one = Interval(1)
    t = Interval(T)
    b1, b2, b4, cj, cj1 = [profile(H2*j) for j in (1, 2, 4, J, J+1)]
    mean_star_square = b2 + ((one+b4)/Interval(2)-b2)/Interval(D)
    residual_square = mean_star_square - Interval(2)*b0*b1 + b0*b0
    cross = cj1 - b0*cj
    value = residual_square - Interval(2)*t*cross + t*t
    norm = one+b0+t
    normalized = value/(norm*norm)
    return {
        'residual_square': residual_square.enclosure(),
        'residual_probe_cross': cross.enclosure(),
        'quadratic': value.enclosure(),
        'l1_normalized_quadratic': normalized.enclosure()
    }, value, normalized


def main():
    # m_0/1, m_1/3, m_2/5 give the raw moments.
    assert [Q(m[k], 2*k+1) for k in range(3)] == [1, 1, 3]
    difference = (uniform_cf(H2*J) - gaussian_cf(H2*J))/Interval(2)
    assert difference.lo > Q(96, 1000)
    tests = {}
    for tag, b0 in [('gaussian_anchor', gaussian_cf(H2)),
                    ('rational_anchor', Interval(Q(31, 32)))]:
        observed, q, qn = quadratic(uniform_cf, b0)
        control, g, gn = quadratic(gaussian_cf, b0)
        assert q.hi < -Q(1, 100000) and qn.hi < -Q(1, 500000)
        assert g.lo > Q(1, 20000) and gn.lo > Q(1, 100000)
        tests[tag] = {'uniform_mixture': observed, 'standard_gaussian': control}
    return {
        'variance': 1, 'fourth_moment': 3,
        'star_axes': D, 'ambient_dimension': D+1, 'points': 2*D+2,
        'h': '1/4', 'probe_radius_squared': str(H2*J),
        'probe_coefficient': '-1/128', 'taylor_order_index': ORDER,
        'TV_lower_bound_via_cosine_test': difference.enclosure(),
        'fixed_coefficients': tests
    }


if __name__ == '__main__':
    print(json.dumps(main(), indent=2))

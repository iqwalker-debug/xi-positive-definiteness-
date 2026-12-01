"""Exact off-origin dimension-four obstruction; run with Python 3.9+.

All polynomial coefficient arrays are in ascending degree. For N=4, projection
of exp(-|w/delta|^2) P(|w/delta|^2) to d coordinates replaces P(z) by
Q_d(z) = E P(z+T), T ~ Gamma((4-d)/2, 1), and introduces delta^(4-d)
after the Gaussian Fourier normalization. All bounds below are global.
"""
from fractions import Fraction as F
from math import comb, factorial
import json


def rising(x, n):
    value = F(1)
    for j in range(n):
        value *= x+j
    return value


def project(p, d):
    alpha = F(4-d, 2)
    return [sum(p[i]*comb(i, j)*rising(alpha, i-j)
                for i in range(j, len(p))) for j in range(len(p))]


def observations(p):
    q = project(p, 1)
    # Constants suppressed: powers delta and Gaussian normalization are nonzero.
    moments = [sum(c*rising(F(1, 2), j+k) for k, c in enumerate(q))
               for j in range(3)]
    # Density derivatives at zero are proportional to q[0] and q[1]-q[0].
    return moments + [q[0], q[1]-q[0], p[0]]


def solve_null(rows):
    """One right-null vector. Require the six listed probes to be independent."""
    a = [list(row) for row in rows]
    k, width = 0, len(a[0])
    pivots = []
    for col in range(width):
        pivot = next((i for i in range(k, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[k], a[pivot] = a[pivot], a[k]
        v = a[k][col]
        a[k] = [x/v for x in a[k]]
        for i in range(len(a)):
            if i != k:
                v = a[i][col]
                a[i] = [x-v*y for x, y in zip(a[i], a[k])]
        pivots.append(col)
        k += 1
        if k == len(a):
            break
    free = [j for j in range(width) if j not in pivots]
    assert len(free) == 1 and len(pivots) == 6
    solution = [F(0)]*width
    solution[free[0]] = F(1)
    for i, col in enumerate(pivots):
        solution[col] = -a[i][free[0]]
    return solution


def evalpoly(p, z):
    return sum(c*z**i for i, c in enumerate(p))


def envelope(p):
    # z^j exp(-h*z) <= 2^j j! for h>=1/2 and z>=0.
    return sum(abs(c)*2**i*factorial(i) for i, c in enumerate(p))


def second_poly(p, h):
    # d²/dy² [p(y²)e^(-h y²)] = e^(-h y²) times this polynomial at y².
    # Each monomial y^(2i) contributes to indices i-1,i,i+1.
    result = [F(0)]*(len(p)+1)
    for i, c in enumerate(p):
        if i:
            result[i-1] += 2*i*(2*i-1)*c
        result[i] -= (8*i+2)*h*c
        result[i+1] += 4*h*h*c
    return result


def main():
    basis = [[F(int(i == j)) for i in range(7)] for j in range(7)]
    p = solve_null(zip(*(observations(b) for b in basis)))
    z = next(j for j in range(1, 8) if evalpoly(p, j))
    # e<3 implies the correction <= -2*3^z*exp(-z) < -2.
    a = -2*3**z/evalpoly(p, z)
    p = [a*x for x in p]
    assert observations(p) == [0]*6 and evalpoly(p, z) == -2*3**z
    q1, q3 = project(p, 1), project(p, 3)
    for bits in range(1, 257):
        delta = F(1, 2**bits)
        h = 1-delta**2
        assert h >= F(1, 2)
        e1 = delta**3*envelope(q1)
        admission = 1-delta*envelope(q3)
        # The second y derivative introduces delta^(-2) in physical x.
        e2 = delta*envelope(second_poly(q1, h))
        if e1 >= F(1, 100) or admission <= F(99, 100):
            continue
        log_upper = -2+e2/(1-e1)
        if log_upper < -F(199, 100):
            break
    else:
        raise ArithmeticError("dyadic scale search failed")

    # Independent radial-moment identity in four-dimensional polar coordinates.
    # The common angular coordinate factor is positive and can be dropped.
    for j in range(3):
        assert sum(c*rising(F(2), k+j) for k, c in enumerate(p)) == 0
    assert q1[0] == q1[1] == p[0] == 0
    return {
        "ambient_dimension": 4, "admitted_dimension": 3, "delta_bits": bits,
        "polynomial_coefficients": list(map(str, p)),
        "moment_orders_matched": list(range(6)),
        "input_derivative_orders_matched_at_zero": [0, 2],
        "exclusion_dimension_origin_ratio": "1",
        "shell_radius_squared": str(delta**2*z), "scaled_shell_radius_squared": z,
        "P_at_shell": str(evalpoly(p, z)), "exclusion_ratio_strict_upper": "-1",
        "admission_ratio_lower": str(admission), "relative_density_error_upper": str(e1),
        "log_density_curvature_upper": str(log_upper),
        "observation_residuals": list(map(str, observations(p))),
        "control": "zero polynomial gives all spectral ratios 1 and log curvature -2",
        "method": "rational nullspace, Gaussian projection, global polynomial envelopes; no grid",
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))

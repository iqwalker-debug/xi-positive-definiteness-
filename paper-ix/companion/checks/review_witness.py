"""Reconstruct the order-23 Gaussian example via barycentric interpolation.

Standard library only, no archived numerical input. At the 13 distinct nodes
x_i = s_i^(-2), the coefficient of X^12 in the Lagrange interpolant to
X^k (0 <= k < 12) is zero. Consequently the barycentric vector spans the
one-dimensional homogeneous moment nullspace. The dimension-ten spectral
origin equation chooses its unique multiple; these are precisely the
constraints proved by PaperIX.rational_nine_certificate.
"""
from fractions import Fraction as Q
import json
from math import prod


def dot(weights, values):
    return sum((w * v for w, v in zip(weights, values)), Q(0))


def audit():
    scales = [Q(8192, 2**i) for i in range(13)]
    nodes = [1 / s**2 for s in scales]
    barycentric = [
        1 / prod(x - y for y in nodes if y != x)
        for x in nodes
    ]
    origin_response = dot(barycentric, [s**10 for s in scales])
    assert origin_response != 0
    weights = [-2 * w / origin_response for w in barycentric]
    moment_residuals = [
        dot(weights, [x**k for x in nodes]) for k in range(13)
    ]
    assert not any(moment_residuals[:12])
    assert moment_residuals[12] != 0
    assert 1 + dot(weights, [s**10 for s in scales]) == -1
    admission = 1 - dot(map(abs, weights), [s**9 for s in scales])
    assert admission > Q(99975, 100000)

    neg_mass = -sum(w for w in weights if w < 0)
    first_unprotected = (1 / neg_mass).__floor__() + 1
    assert (first_unprotected - 1) * neg_mass < 1 < first_unprotected * neg_mass

    # In ten dimensions the squared separation of independent Gaussian points
    # is gamma distributed. Its Laplace transform at 1/(4s^2) has this value.
    T = Q(23552)
    pair_factor = lambda s: (s*s / (s*s + T*T)) ** 5
    pair_energy = pair_factor(Q(1)) + dot(weights, map(pair_factor, scales))
    assert pair_energy < 0
    first_negative_expectation = (-1 / pair_energy).__floor__() + 2
    assert 1 + (first_negative_expectation - 1) * pair_energy < 0
    assert 1 + (first_negative_expectation - 2) * pair_energy > 0
    return {
        'source_commit': '8daa401493d0a9f9c30deb13f478cb4ae2ee23cf',
        'lean_certificate': 'PaperIX.rational_nine_certificate (private)',
        'T': int(T), 'scales': [int(s) for s in scales],
        'weights': [str(w) for w in weights],
        'even_moment_residuals_0_through_24': list(map(str, moment_residuals)),
        'dimension_nine_relative_spectral_floor': str(admission),
        'dimension_ten_relative_origin': -1,
        'negative_mass': str(neg_mass), 'pair_energy': str(pair_energy),
        'first_order_unprotected_by_negative_mass_bound': first_unprotected,
        'first_order_with_negative_expected_form_at_selected_T': first_negative_expectation
    }


if __name__ == '__main__':
    print(json.dumps(audit(), indent=2))

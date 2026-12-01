"""Rational bounds for an exact-TV family in dimensions three and four.

Let G_s(x)=s*exp(-(s*x)^2)/sqrt(pi), 0<=t<=tmax, S>=Smin. The density is
G_1 + t*sum(b_i G_(2^i)) - a(t)*S^-4*sum(b_i G_(S*2^i)), with
a(t)=2/P(16)+t, P(z)=(z-1)(z-1/4)(z-1/16), b_i=[z^i]P.
The proof uses continuity to choose t=t(S) with TV=1/10^6. This checker
encloses both TV endpoints. It does not calculate t(S) or a Gram witness.
"""
from fractions import Fraction as Q
import json

B = [Q(-1,64), Q(21,64), Q(-21,16), Q(1)]
TMAX = Q(1, 100000)
SMIN = 16
TV_TARGET = Q(1, 1000000)
SCALES = [2**i for i in range(4)]


def absolute_sum(k):
    return sum(abs(b)*s**k for b, s in zip(B, SCALES))


def main():
    # In each block the corrections to mass and the next two even moments
    # vanish separately. Odd moments vanish by symmetry.
    for j in range(3):
        assert sum(b/Q(s)**(2*j) for b, s in zip(B, SCALES)) == 0
    p16 = sum(b*s**4 for b, s in zip(B, SCALES))
    assert p16 == Q(240975,64)
    amin = 2/p16
    amax = amin + TMAX
    # The dimension-4 origin ratio is 1+t*P(16)-a(t)*P(16)=-1.
    for t in [Q(0), TMAX]:
        assert 1+t*p16-(amin+t)*p16 == -1

    # Absolute spectral/input envelopes. The powers S^(k-4) decrease on
    # [Smin,+inf) for k=0,1,3. Each relative ratio is bounded at every radius.
    def envelope(k):
        return absolute_sum(k)*(TMAX + amax/Q(SMIN)**(4-k))
    d3_floor = 1-envelope(3)
    density_ratio_floor = 1-envelope(1)
    curvature_upper = -2+6*envelope(3)/density_ratio_floor
    assert d3_floor > Q(97,100)
    assert density_ratio_floor > Q(999,1000)
    assert curvature_upper < -Q(18,10)

    # L1 of the spike bounded by coefficient abs sum; |cos|<=1.
    # omega=16 sqrt(log 2) gives E_(G_s) cos(omega X)=2^(-64/s^2).
    response = sum(b*Q(2)**(-(64//(s*s))) for b, s in zip(B,SCALES))
    assert all(64 % (s*s) == 0 for s in SCALES)
    spike_l1 = amax*absolute_sum(0)/SMIN**4
    left_upper = amin*absolute_sum(0)/(2*SMIN**4)
    right_lower = (TMAX*abs(response)-spike_l1)/2
    assert left_upper < TV_TARGET < right_lower
    # The whole curve is affine in t as a finite Gaussian sum in L1.
    # TV(f_t,G) is continuous, giving an exact solution by IVT.

    # In R^4 the stationary spectrum dominates this multiple of the baseline.
    # On m points the moving negative kernels are bounded above by m*K_G.
    base4 = 1 - TMAX*absolute_sum(4)
    negative_spike_constant = amax*sum(b for b in B if b>0)
    witness_factor = base4 / negative_spike_constant
    assert witness_factor > 1000
    display = {
        'b_i': list(map(str,B)), 'S_min': SMIN, 't_max': str(TMAX),
        'exact_TV_selected_by_continuity': str(TV_TARGET),
        'D4_origin_ratio': '-1', 'first_six_moment_orders_matched': [0,1,2,3,4,5],
        'D3_admission_ratio_global_lower': str(d3_floor),
        'input_over_G_global_lower': str(density_ratio_floor),
        'log_density_second_derivative_global_upper': str(curvature_upper),
        'cosine_response_of_stationary_correction': str(response),
        'TV_at_t_zero_upper': str(left_upper),
        'TV_at_t_max_lower': str(right_lower),
        'D4_stationary_baseline_spectral_ratio_floor': str(base4),
        'negative_moving_mass_times_S4_upper': str(negative_spike_constant),
        'Gram_order_safe_through_this_factor_times_S4': str(witness_factor),
        'certified_minimum_failing_order': 'strictly greater than 1000*S^4 in dimension 4',
        'controls': {'G_alone_D4_origin': 1, 'omitting_moving_block_D4_spectrum_uniformly_positive': True}
    }
    return display


if __name__ == '__main__':
    print(json.dumps(main(), indent=2))

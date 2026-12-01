"""Two uniform finite Gram certificates for the fixed-TV family, using Fractions.

All distances are specified implicitly. The first design uses two shells with
disjoint orthogonal axes.  The second reproduces the symmetric short-step star
and one orthogonal probe of the general construction. The recorded margins
are conservative one-sided rational bounds, not enumerated eigenvalues.
"""
from fractions import Fraction as Q
import json

B = [Q(-1, 64), Q(21, 64), Q(-21, 16), Q(1)]
SCALES = [1, 2, 4, 8]
TMAX, R, SMIN = Q(1, 100000), Q(1, 10**6), 16
A0 = 2 / sum(b*s**4 for b, s in zip(B, SCALES))
AMAX = A0 + TMAX
L1_B = sum(map(abs, B))
MASS_MINUS = -sum(b for b in B if b < 0)
MASS_PLUS = sum(b for b in B if b > 0)
MOVING_L1 = AMAX * L1_B / SMIN**4
CORRECTION_L1 = TMAX * L1_B + MOVING_L1
MASS_UPPER = 1 + TMAX*MASS_PLUS + AMAX*MASS_MINUS/SMIN**4

def lower_t():
    # H = (G8-G4) + (5/16)(G2-G4) + (1/64)(G2-G1).
    # Along log scale the density derivative has L1 norm E|1-Z²|=4 phi(1)
    # = sqrt(8/(pi e))<1. Here Z is standard normal. log 2 < 7/10.
    z = Q(7, 10)
    assert 1+z+z*z/2+z**3/6 > 2
    assert MASS_PLUS == 1 + Q(5,16) + Q(1,64)
    stationary_tv_upper = Q(7,20)*MASS_PLUS
    result = (R-MOVING_L1/2)/stationary_tv_upper
    assert 0 < result < TMAX
    return result

def two_shell():
    # h²=−256 log(q). Points are 0; first n1 axes at h, next n2 at sqrt(21)h.
    # Distinct nonzero points are orthogonal. For G_s, the form equals
    # P(z)^2 + c1²(1-z²)/n1+c2²(1-z^42)/n2, z=exp(-h²/(4s²)).
    q, degree = Q(31,32), 21
    z = [q**(64//(s*s)) for s in SCALES]
    ratio = (z[3]-z[0])/(z[3]**degree-z[0]**degree)
    c1, c2 = 1/(1+ratio), -ratio/(1+ratio)
    c0 = -c1*z[0]-c2*z[0]**degree
    def p(w):
        return c0+c1*w+c2*w**degree
    assert c1-c2 == 1 and p(z[0]) == p(z[3]) == 0
    response = sum(b*p(w)**2 for b,w in zip(B,z))
    assert response < -Q(66,1000)
    # For every moving scale s>=16, q<=z_s<=1 and P decreases on [q,1].
    assert c1+degree*c2*q**(degree-1)<0 and p(q)==0
    moving_upper = AMAX*MASS_MINUS*p(1)**2/SMIN**4
    n1, n2 = 3040000, 4960000
    diagonal_upper = MASS_UPPER*(c1*c1/n1+c2*c2/n2)
    upper = lower_t()*response+moving_upper+diagonal_upper
    assert upper < -Q(1,10**8)
    # The pure G_1 positive control is exactly its diagonal contribution.
    positive_control = c1*c1*(1-z[0]**2)/n1+c2*c2*(1-z[0]**(2*degree))/n2
    assert positive_control>0
    return dict(q=str(q), second_squared_radius_ratio=degree, axes=[n1,n2],
                dimension=n1+n2, points=1+n1+n2, distinct_kernel_values=6,
                h_squared="−256 log(31/32)", coefficients="(c0,c1/n1 repeated n1 times,c2/n2 repeated n2 times); see code",
                stationary_response_upper="-66/1000", certified_form_upper="-1/100000000",
                positive_control="strictly positive (checked exactly)", count_includes_origin=True)

def one_probe():
    # v=h²/4. beta=e^(-v) is the Gaussian star-to-origin kernel.
    # The normalized residual is (average_{±he_i} kernel_vector − beta*origin)/v.
    v, d = Q(1,2**36), 30000000000000
    # w_s=(e^(-v/s²)-e^(-v))/v is in [0,1], within v of 1−s^-2
    # by writing it as an integral from 1/s² to 1. The baseline gives w_1=0.
    bprobe = sum(b*(1-Q(1,s*s))*Q(2)**(-(64//(s*s))) for b,s in zip(B,SCALES))
    cross_lower = lower_t()*(bprobe-v*L1_B)-MOVING_L1
    # The first 3 even-moment cancellations hold also for (1-s^-2)^2 in BOTH
    # signed blocks. Thus the continuous w_s² energy is <=2v*CORRECTION_L1;
    # the remaining diagonal correction <=2*MASS_UPPER/d.
    norm_upper = 2*v*CORRECTION_L1+2*MASS_UPPER/d
    schur_upper = norm_upper-cross_lower**2
    assert cross_lower>0 and schur_upper < -Q(1,10**13)
    return dict(v=str(v), perpendicular_axes=d, probe_radius="16 sqrt(log(2))",
                dimension=d+1, points=2*d+2, normalized_residual_norm_squared_upper=str(norm_upper),
                normalized_probe_pairing_lower=str(cross_lower),
                compressed_determinant_upper=str(schur_upper))

if __name__=="__main__":
    for j in range(3):
        assert sum(b/Q(s)**(2*j) for b,s in zip(B,SCALES)) == 0
    print(json.dumps(dict(assumptions="fixed-TV family, every real S>=16 and every t in [0,10^-5] giving TV=10^-6",
                          lower_t=str(lower_t()),two_shell=two_shell(),one_probe=one_probe()),indent=2))

"""Certify even-dimensional heat endpoints from D10 through D42.
Run beside the other Paper II scripts. See even-heat-through-d42.md.
"""
from fractions import Fraction
from math import factorial, comb

from flint import arb, arb_poly, ctx, fmpq, fmpq_mpoly_ctx
from certify_sharp import K, RHO, ball, sup_bound, taylor_coeffs, theta_polys
from d10_origin_contour import enclose
from d10_spectral_origin import run as real_axis


def check_global(bits, dimension=10):
    ctx.prec = bits
    if dimension == 10:
        lam, upper = Fraction(-398449, 10**6), Fraction(-398448, 10**6)
    elif dimension == 12:
        lam, upper = Fraction(-2727315988, 10**9), Fraction(-2727315987, 10**9)
    else:
        brackets = {
            14: -505860523,
            16: -740862649,
            18: -978024127,
            20: -1217139547,
            22: -1457875357,
            24: -1699905563,
            26: -1942952809,
            28: -2186793755,
            30: -2431252762,
            32: -2676192988,
            34: -2921508055,
            36: -3167115139,
            38: -3412949537,
            40: -3658960483,
            42: -3905107955,
        }
        low=brackets[dimension]
        lam,upper=Fraction(low,10**8),Fraction(low+1,10**8)
    m = dimension//2
    sign = (-1)**m
    L = ball(lam).union(ball(upper))
    # g(x)=exp(lambda*x)*Phi(sqrt(x)). Enclose its Taylor coefficients.
    theta = taylor_coeffs(theta_polys(2*K))
    center = ball((lam + upper)/2)
    shift = L - center
    shift_powers = [arb(1)]
    for _ in range(m+1):
        shift_powers.append(shift_powers[-1]*shift)
    heats = [arb(1)]
    for j in range(1,K+1):
        heats.append(heats[-1]*center/j)
    g = [sum(theta[i]*heats[k-i] for i in range(k+1)) for k in range(K+1)]
    rho = ball(RHO)
    M = sup_bound()*(abs(center)*rho).exp()
    D = arb(1)/4

    def certify(order, left, right):
        # g_lambda = exp(shift*x) g_center. Discard the positive exponential.
        # Apply Leibniz to the center polynomial. Translate each derivative
        # to the cell midpoint before multiplying by the interval shift.
        coefficients = [comb(order,j)*shift_powers[order-j] for j in range(order+1)]
        polynomial = arb_poly(g)
        derivatives = []
        remainder = arb(0)
        for j, weight in enumerate(coefficients):
            derivatives.append(polynomial)
            ratio = (arb(K+2)/(K+1))**j*D/rho
            assert ratio < 1
            remainder += abs(weight)*M*D**(-j)*arb(K+1)**j*(D/rho)**(K+1)/(1-ratio)
            polynomial = polynomial.derivative()
        def cover(a,b,depth):
            mid=(a+b)/2
            translation = arb_poly([ball(mid),1])
            shifted = sum((derivative(translation)*weight for derivative,weight in zip(derivatives,coefficients)),arb_poly([]))*sign
            radius=ball((b-a)/2)
            if shifted(arb(0,radius)) > remainder:
                return 1
            if depth>=15:
                raise ArithmeticError((dimension,order,a,b,remainder))
            return cover(a,mid,depth+1)+cover(mid,b,depth+1)
        return cover(left,right,0)

    def signed_origin(order):
        derivative = sum(comb(order,j)*shift_powers[order-j]*g[j]*factorial(j)
                         for j in range(order+1))
        return (-1)**order * derivative

    assert signed_origin(m) < 0
    # For k(x) = f_(d-1)(sqrt(x)), k'(x) = -pi*f_(d+1)(sqrt(x)).
    # Its positive origin and single maximum imply positivity everywhere.
    assert signed_origin(m-1) > 0
    split = Fraction(1,32) if dimension >= 22 else Fraction(1,16)
    if dimension >= 36:
        split = Fraction(1,40)
    derivative_cells=certify(m+1,Fraction(0),split)
    positive_cells=certify(m,split,Fraction(1,4))

    # For r>=1/2 certify each theta summand individually by the Paper II
    # recurrence for (-d/dx-lambda)^m H, x=r^2, with a positive prefactor.
    ring=fmpq_mpoly_ctx.get(("z","u","h"))
    z,u,h=ring.gens()
    r=z+fmpq(1,2)
    c=fmpq(8539,1000)
    X=c*(1+2*z+2*z*z)+u
    assert arb.pi()*arb(1).exp()>ball(Fraction(8539,1000))
    # With u=X-c*(1+2z+2z²), the theta trajectory has du/dr=2X-c*(2+4z).
    w=2*X**2-3*X
    for k in range(m):
        w=(r*(2*X-fmpq(1,2))+2*k-2*h*r*r)*w-r*(w.derivative(0)+(2*X-c*(2+4*z))*w.derivative(1))
    tail={}
    for (i,j,k),a in w.to_dict().items():
        tail.setdefault((i,j),{})[k]=a
    assert (0,0) in tail
    for row in tail.values():
        value=arb(0)
        for k in reversed(range(max(row)+1)):
            value=value*L+arb(row.get(k,0))
        assert value>0
    assert enclose(lam.numerator,lam.denominator,bits,dimension)>0
    assert enclose(upper.numerator,upper.denominator,bits,dimension)<0
    if dimension == 10:
        assert enclose(-398448207016,10**12,bits)>0
        assert enclose(-398448207015,10**12,bits)<0
    else:
        assert real_axis(bits,lam.numerator,lam.denominator,dimension)>0
        assert real_axis(bits,upper.numerator,upper.denominator,dimension)<0
    print(bits, dimension, "PASS", derivative_cells, positive_cells, len(tail), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    for precision in (512,768):
        for dimension in range(10,43,2):
            check_global(precision,dimension)

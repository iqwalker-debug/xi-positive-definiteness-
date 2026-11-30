"""Certify paired Xi heat endpoints and the edges used in the one-crossing bands.
Run beside the other Paper II scripts. See xi-one-crossing-bands.md.
"""
from fractions import Fraction
from math import factorial, comb

from flint import arb, arb_poly, ctx, fmpq, fmpq_mpoly_ctx
from certify_sharp import K as BASE_DEGREE, RHO, ball, sup_bound, taylor_coeffs, theta_polys
from d10_origin_contour import enclose
from d10_spectral_origin import run as real_axis


def check_global(bits, dimension=10, *, odd_edge=False):
    ctx.prec = bits
    K = 168 if dimension >= 46 else BASE_DEGREE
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
            44: -4151360261,
            46: -4397692186,
            48: -4644083590,
            50: -4890518327,
            52: -5136983415,
            54: -5383468386,
            56: -5629964787,
        }
        low=brackets[dimension]
        lam,upper=Fraction(low,10**8),Fraction(low+1,10**8)
    if odd_edge:
        # Candidate enclosure for the neighboring odd endpoint (d+1).
        odd_lower = {
            10: -156452214,
            12: -389117330,
            14: -623091285,
            16: -859180628,
            18: -1097357708,
            20: -1337326202,
            22: -1578747291,
            24: -1821317233,
            26: -2064786062,
            28: -2308955359,
            30: -2553669997,
            32: -2798809324,
            34: -3044279509,
            36: -3290007382,
            38: -3535935663,
            40: -3782019305,
            42: -4028222714,
            44: -4274517635,
            46: -4520881545,
            48: -4767296419,
            50: -5013747784,
            52: -5260223985,
            54: -5506715619,
            56: -5753215084,
        }
        numerator = odd_lower[dimension]
        assert Fraction(numerator+1,10**8) < lam
        lam,upper = Fraction(numerator,10**8), Fraction(numerator+1,10**8)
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

    if odd_edge:
        def origin_polynomial(parameter):
            value = arb(0)
            for j in range(m+1):
                value = value*ball(parameter) + theta[j]/factorial(m-j)
            return sign*value
        assert origin_polynomial(lam)>0 and origin_polynomial(upper)<0
    else:
        assert signed_origin(m) < 0
    # For k(x) = f_(d-1)(sqrt(x)), k'(x) = -pi*f_(d+1)(sqrt(x)).
    # Its positive origin and single maximum imply positivity everywhere.
    assert signed_origin(m-1) > 0
    split = Fraction(2,3*dimension)
    derivative_cells=certify(m+1,Fraction(0),split)
    if odd_edge:
        print(bits, dimension+1, "PASS odd bracket and derivative", derivative_cells, flush=True)
        return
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
    for dimension in range(10,57,2):
        for precision in ((768,1024) if dimension >= 46 else (512,768)):
            check_global(precision,dimension)
            check_global(precision,dimension,odd_edge=True)

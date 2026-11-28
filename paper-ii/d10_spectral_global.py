"""Even-dimensional spectral shape on their candidate endpoint brackets. Run beside the other
Paper II scripts. See the projection argument in d10-spectral-global.md.
"""
from fractions import Fraction
from math import prod

from flint import arb, ctx, fmpq, fmpq_mpoly_ctx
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
        brackets={14:-505860523,16:-740862649,18:-978024127}
        low=brackets[dimension]
        lam,upper=Fraction(low,10**8),Fraction(low+1,10**8)
    m = dimension//2
    sign = (-1)**m
    L = ball(lam).union(ball(upper))
    # g(x)=exp(lambda*x)*Phi(sqrt(x)). Enclose its Taylor coefficients.
    theta = taylor_coeffs(theta_polys(2*K))
    heats = [arb(1)]
    for j in range(1,K+1):
        heats.append(heats[-1]*L/j)
    g = [sum(theta[i]*heats[k-i] for i in range(k+1)) for k in range(K+1)]
    rho = ball(RHO)
    M = sup_bound()*(abs(L)*rho).exp()
    D = arb(1)/4

    def certify(order, left, right):
        coeff = [sign*g[k]*prod(range(k-order+1,k+1)) for k in range(order,K+1)]
        # Cauchy tail for the differentiated Taylor series on [0,1/4].
        ratio = (arb(K+2)/(K+1))**order*D/rho
        assert ratio < 1
        remainder = M*D**(-order)*arb(K+1)**order*(D/rho)**(K+1)/(1-ratio)
        def cover(a,b,depth):
            x = ball(a).union(ball(b))
            p = arb(0)
            for v in reversed(coeff):
                p=p*x+v
            if p > remainder:
                return 1
            if depth>=30:
                raise ArithmeticError((order,a,b,p,remainder))
            mid=(a+b)/2
            return cover(a,mid,depth+1)+cover(mid,b,depth+1)
        return cover(left,right,0)

    assert sign*g[m]<0
    derivative_cells=certify(m+1,Fraction(0),Fraction(1,16))
    positive_cells=certify(m,Fraction(1,16),Fraction(1,4))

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
        for dimension in (10,12,14,16,18):
            check_global(precision,dimension)

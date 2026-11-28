"""Quartic heat kernel checks. Requires python-flint 0.9.0; run without -O."""
from fractions import Fraction
from math import factorial
from flint import acb, arb, ctx

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")


def ball(q):
    q = Fraction(q)
    return arb(q.numerator) / q.denominator


def hermite(m, x):
    previous, current = arb(1), 2*x
    for j in range(1, m):
        previous, current = current, 2*x*current - 2*j*previous
    return current if m else previous


def taylor_factor(m, y):
    # (-1)^m times m! times the coefficient of t^m in exp(-2yt-t^2).
    return sum((-1)**j * (factorial(m)//(factorial(j)*factorial(m-2*j)))
               * (2*y)**(m-2*j) for j in range(m//2+1))


def check_roots(bits):
    ctx.prec = bits
    upper = Fraction(1, 2**55)  # H_1 has largest zero exactly zero.
    assert hermite(1, ball(0)).is_zero()
    assert hermite(1, ball(-upper)) < 0 < hermite(1, ball(upper))
    for m in range(2, 65):
        lower = upper
        upper = Fraction(2*m)
        # Classical interlacing puts at most one root to the right of the
        # preceding upper bound. Two strict signs prove there is exactly one.
        assert hermite(m, ball(lower)) < 0 < hermite(m, ball(upper))
        while upper-lower > Fraction(1, 2**55):
            mid = (lower+upper)/2
            v = hermite(m, ball(mid))
            if v < 0:
                lower = mid
            else:
                assert v > 0
                upper = mid
        assert taylor_factor(m, ball(lower)) < 0 < taylor_factor(m, ball(upper))
        if m in (2,3,8,32,64):
            print(bits, 'quartic d=', 2*m+1, 'endpoint ball',
                  (-2*ball(upper)).union(-2*ball(lower)))


def projected_origin(lam):
    # Dimension two: f_2(0) equals a positive constant times this integral
    # of the lifted three-dimensional signed density. No root formula used.
    def integrand(t, analytic):
        return (2*t*t-lam) * (-t**4+lam*t*t).exp()
    value = acb.integral(integrand, 0, 4, abs_tol=arb(2)**-100).real
    # t>=4, 0<=lam<=2: exponent <= -t^4/2 <= -32*t;
    # |2*t^2-lam| <= 2*t^2. Integrate 2*t^2 exp(-32*t) explicitly.
    assert 0 <= lam <= 2
    k = arb(32)
    tail = 2*(-4*k).exp()*(16/k + 8/k**2 + 2/k**3)
    return value + arb(0, tail.upper())


if __name__ == '__main__':
    for precision in (256,512):
        check_roots(precision)
        left, right = projected_origin(0), projected_origin(2)
        assert left > 0 > right
        print(precision, 'D2 projected origin (unscaled)', left, right)
    print('PASS')

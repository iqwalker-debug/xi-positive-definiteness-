"""Independent 192/256-bit interval checks of the D=9, order-23 witness bounds.

python witness_interval.py                  # outward-rounded binary intervals
python witness_interval.py --backend arb    # native python-flint/Arb if installed
No archived coefficients or archived floating-point results are input. The two
integer thresholds to verify are fixed test targets, checked on both sides.
"""
import argparse
from fractions import Fraction
import json

LOWER = 501271493056942068393588000506357516871
UPPER = 406730186550368431141713371238387509476834423


def binary_round(x, bits, upper):
    """Round rational x outward to bits significant binary digits."""
    x = Fraction(x)
    if not x:
        return x
    a = abs(x)
    e = a.numerator.bit_length()-a.denominator.bit_length()
    if a < Fraction(2)**e:
        e -= 1
    step = Fraction(2)**(e+1-bits)
    n = -((-x)//step) if upper else x//step
    return n*step


def binary_backend(bits):
    class Interval:
        def __init__(self, lo, hi=None):
            self.lo = binary_round(lo, bits, False)
            self.hi = binary_round(lo if hi is None else hi, bits, True)
            assert self.lo <= self.hi

        def __add__(self, t):
            return Interval(self.lo+t.lo, self.hi+t.hi)

        def __sub__(self, t):
            return Interval(self.lo-t.hi, self.hi-t.lo)

        def __mul__(self, t):
            vals = [a*b for a in (self.lo, self.hi) for b in (t.lo, t.hi)]
            return Interval(min(vals), max(vals))

        def __truediv__(self, t):
            assert not t.lo <= 0 <= t.hi
            vals = [a/b for a in (self.lo, self.hi) for b in (t.lo, t.hi)]
            return Interval(min(vals), max(vals))

        def __pow__(self, k):
            if k < 0:
                return Interval(1)/(self**(-k))
            result = Interval(1)
            for _ in range(k):
                result = result*self
            return result

        def __lt__(self, t):
            return self.hi < t.lo

        def __str__(self):
            return f"[{self.lo}, {self.hi}]"
    return Interval


def verify(number):
    # Coefficients of product_{j=0}^11 (1-q^j z). Compute them by the
    # finite q-binomial coefficient ratio instead of polynomial multiplication.
    one, zero = number(1), number(0)
    q = one/number(4)
    S = number(8192)
    T = number(23552)
    p = one
    for j in range(12):
        p = p*(one-q**j/number(1024))
    scale = number(2)/p/(S**10)
    b = one
    mass = zero
    pair = (one+T*T)**(-5)
    for i in range(13):
        w = zero-scale*b
        if i % 2 == 0:
            assert w < zero
            mass = mass - w
        else:
            assert zero < w
        s = S/number(2**i)
        pair = pair+w*(one+(T/s)**2)**(-5)
        if i < 12:
            b = (zero-b)*q**i*(one-q**(12-i))/(one-q**(i+1))
    assert pair < zero and zero < mass
    # These four strict comparisons also validate the reported integer thresholds.
    assert number(LOWER-1)*mass < one < number(LOWER)*mass
    assert one+number(UPPER-1)*pair < zero < one+number(UPPER-2)*pair
    return dict(negative_mass=str(mass), independent_pair_mean=str(pair),
                tested_lower=LOWER, tested_upper=UPPER, both_neighbor_tests="PASS")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--backend', choices=['dyadic','arb'], default='dyadic')
    backend = parser.parse_args().backend
    records = []
    for bits in (192, 256):
        if backend == 'arb':
            import flint
            flint.ctx.prec = bits
            number = flint.arb
        else:
            number = binary_backend(bits)
        records.append(dict(significant_bits=bits, **verify(number)))
    print(json.dumps(dict(backend=backend, cases=records), indent=2))


if __name__ == "__main__":
    main()

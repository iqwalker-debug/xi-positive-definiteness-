"""Arb certificate that  I9 = ∫_0^∞ Ξ(t) t^9 dt < 0,  Ξ(t) = ξ(1/2+it).

Consequence (with Ξ(0) > 0): M9 = ∫_0^∞ F(t) t^9 dt < 0 for F = Ξ/Ξ(0), so the
radial kernel F(‖x−y‖) is not positive semidefinite on R^10 (its total integral
∝ M9 would have to be ≥ 0).

Method
  [0, T]: python-flint acb.integral of the entire function z ↦ ξ(1/2+iz) z^9
          (rigorous Gauss–Legendre/ellipse error bounds), real part taken.
  [T, ∞): analytic tail bound, T = 100, for t ≥ T ≥ 10, s = 1/2+it:
     |ξ(s)| = ½|s||s−1| π^{-1/4} |Γ(s/2)| |ζ(s)|
     |s||s−1| = t²+1/4 ≤ 2t²
     |ζ(s)| ≤ |s/(s−1)| + 1/2 + |s| ≤ t + 3          (Euler–Maclaurin, N = 1:
            ζ(s) = s/(s−1) − 1/2 − s∫_1^∞({u}−1/2)u^{−s−1}du, |{u}−1/2| ≤ 1/2)
     |Γ(z)| ≤ √(2π)|z|^{-1/4} e^{−(t/2)θ − 1/4} e^{1/(6|z|)},  z = 1/4+it/2,
            θ = arg z ≥ π/2 − 1/(2t)   (Stirling with |remainder| ≤ 1/(12|z|cos²(θ/2)),
            cos²(θ/2) ≥ 1/2 for 0 < θ < π/2; DLMF §5.11)
          ⇒ |Γ(z)| ≤ √(2π) e^{−πt/4} e^{1/(3t)} ≤ 1.04 √(2π) e^{−πt/4}
     ⇒ |ξ(s)| t^9 ≤ C t^12 e^{−πt/4},  C = 1.04·1.3·π^{-1/4}√(2π)  (t+3 ≤ 1.3t)
     ∫_T^∞ t^12 e^{−at} dt ≤ T^12 e^{−aT}/(a − 12/T),  a = π/4  (log-derivative ≤ 12/T − a).
"""
import sys, flint
from flint import acb, arb, ctx

def certify(prec, T=100, piece=5):
    ctx.prec = prec
    half = arb(1) / 2
    pi = arb.pi()
    def xi_z9(z, analytic):
        s = acb(half) + acb(0, 1) * z
        xi = half * s * (s - 1) * acb(pi) ** (-s / 2) * (s / 2).gamma() * s.zeta()
        return xi * z ** 9
    total = acb(0)
    for k in range(T // piece):
        a, b = acb(k * piece), acb((k + 1) * piece)
        total += acb.integral(xi_z9, a, b)
    head = total.real
    a_ = pi / 4
    C = arb("1.04") * arb("1.3") * pi ** (-arb(1) / 4) * (2 * pi).sqrt()
    tail = C * arb(T) ** 12 * (-a_ * T).exp() / (a_ - arb(12) / T)
    upper = head + tail                     # I9 ≤ head + tail  (tail ≥ |∫_T^∞|)
    xi0 = (half * half * (half - 1) * pi ** (-half / 2) * (half / 2).gamma() * acb(half).zeta()).real
    return head, tail, upper, xi0, total.imag

ok = True
for prec in (192, 256):
    head, tail, upper, xi0, im = certify(prec)
    neg = upper < 0          # arb comparison: True only if the whole ball is < 0
    pos0 = xi0 > 0
    ok &= bool(neg and pos0)
    print(f"prec {prec}:")
    print(f"  ∫_0^100 ξ(1/2+it) t^9 dt  ∈ {head.str(15, radius=True)}")
    print(f"  imag part (should contain 0) {im.str(5, radius=True)}")
    print(f"  tail bound |∫_100^∞| ≤ {tail.str(5)}")
    print(f"  I9 upper = {upper.str(15, radius=True)}   certified < 0: {neg}")
    print(f"  Ξ(0) = {xi0.str(15, radius=True)}   certified > 0: {pos0}")
    print(f"  M9 = I9/Ξ(0) ≈ {(head / xi0).str(12)}")
print("CERTIFIED" if ok else "NOT CERTIFIED")
sys.exit(0 if ok else 1)

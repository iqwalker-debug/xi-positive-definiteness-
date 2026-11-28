# A single moving spectral zero on 18 Xi heat-parameter intervals

Let d=2m run over the even integers from 10 to 44. Write E_j for the positive-semidefiniteness endpoint of the heat-deformed Xi profile in dimension j, using the normalization of [Paper II](Paper-II.tex). For every E_(d+1)<λ≤E_d, the spectral density in dimension d+1 has precisely one positive radial zero. It is strictly negative below that radius and strictly positive above. Its squared radius increases strictly with λ. At λ=E_(d+1) the density vanishes at zero and is strictly positive at every positive radius.

| Dimension | Strict lower bound | Strict upper bound |
|---:|---:|---:|
| 43 | −40.28222714 | −40.28222713 |
| 44 | −41.51360261 | −41.51360260 |
| 45 | −42.74517635 | −42.74517634 |

## Interpolation argument

Use Q_j=(-1)^j exp(−λx) ∂_x^j [exp(λx)H(x)] from Paper II and x=r². For the chosen even d, let a be the lower rational bound in the candidate odd bracket and b the upper rational bound in the even bracket. The split is s=2/(3d). At b the even certificate gives strict positivity of the (d−1)-dimensional density at zero. The single-maximum argument in the [even proof](even-heat-through-d42.md) gives strict positivity at every radius. Consequently Q_(m−1)(x;b)>0 everywhere. For λ<b, apply Leibniz to exp(−(b−λ)x)g_b(x). Restriction to smaller odd dimensions supplies nonnegative lower signed derivatives and the term of order m−1 is strictly positive. This proves Q_(m−1)>0 throughout [a,b].

For fixed x, differentiation in λ gives ∂_λ Q_m=−m Q_(m−1) and ∂²_λ Q_(m+1)=m(m+1)Q_(m−1). Thus Q_m decreases strictly and Q_(m+1) is convex in λ. On 0≤x≤s the verifier gives Q_(m+1)<0 at a and b by checking the signed (m+1)st derivative with sign (−1)^m. Convexity extends negativity throughout the parameter interval. On x≥s the even certificate gives Q_m(x;b)>0, which extends leftward by monotonicity. Hence exp(λx)Q_m increases strictly up to s and stays positive thereafter.

At x=0 the odd-edge origin checks give opposite signs across its bracket. Strict decrease in λ yields a unique root there, with positive sign at the lower end a. At the root the global shape proves admission. Above the root and up to b the negative origin excludes admission. Downward closure extends this to the exact odd-dimensional half-line. The even endpoint follows from the projection, origin-sign and uniqueness checks as in the even proof. This supplies both endpoints from the same pair of certificates.

Above the odd endpoint, let x(λ) denote the unique zero. There ∂_x Q_m=−Q_(m+1)>0. Implicit differentiation gives x′(λ)=m Q_(m−1)/(−Q_(m+1))>0 with all quantities evaluated at the zero. Continuity and the strict spatial derivative at the odd endpoint give x(λ)→0 there. This is a finite-dimensional theorem with verification at the two parameter edges for each d. Its applicability to arbitrarily high dimensions is open.

## Replay and literature

Install the pinned requirements and run python d10_spectral_global.py in paper-ii with assertions enabled. The even-edge certificate includes both independent origin integral formulas and the infinite-radius tail. The odd-edge certificate supplies the polynomial origin signs and the short-radius derivative check. The analytic interpolation connects the edges. The full proof depends on the earlier Fourier and downward-closure lemmas and has not been formalized in Lean or independently refereed.

[Schoenberg (1938)](https://www.math.ucdavis.edu/~saito/data/high-dimensions/schoenberg.pdf) treats radial positive definiteness. [Grafakos and Teschl (2013)](https://doi.org/10.1007/s00041-012-9242-5) give the radial Fourier dimension recurrence. [Csordas (1998)](https://web.math.pmf.unizg.hr/glasnik/33.1/33105.pdf) studies convexity of the Xi theta density. [Csordas (2013 preprint)](https://arxiv.org/abs/1309.0055) studies positive definite kernels associated with the Xi Fourier transform. A targeted search found no earlier explicit classification of these heat endpoints or statement of the one-crossing bands for this profile. Priority remains unconfirmed. The coefficient identities and convexity interpolation are elementary.

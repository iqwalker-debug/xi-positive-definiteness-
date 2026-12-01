# Specialist review of Gaussian moment matching and spherical marginals

**Manuscript under review.** Ian Walker, *Gaussian moment matching and the largest admissible dimension*, 1 December 2026, pages 1–5.

Let \(g\) be the standard normal density. Fix an integer \(m\ge1\), \(C>1\) and \(0<\eta<1\). Consider positive, even, real-analytic Schwartz densities \(f\) with \(f\le Cg\), \(-(\log f)''\ge\eta\), and Gaussian moments through degree \(2m\). At exact total variation distance \(r=\tfrac12\int|f-g|\), the manuscript claims that the largest dimension admitting one of these densities as a spherical marginal has order \(r^{-2/m}\) as \(r\downarrow0\). Both constants may depend on \(m,C,\eta\).

## Equivalence with radial positive definiteness

Write \(K(t)=\int\cos(tx)f(x)\,dx\). If \(x\mapsto K(\|x\|)\) is positive definite on \(\mathbb R^d\), its continuity and value one at zero give a unique probability law by Bochner’s theorem. Every orthogonal transformation leaves its characteristic function unchanged. Uniqueness therefore makes the law rotationally invariant. If \(R\) has its radius distribution and \(U\) is independent and uniform on the unit sphere, then \(RU\) has that law, including any mass at zero. Restriction to the first coordinate gives the characteristic function of \(f\). Conversely, if \(RU_1\) has density \(f\), rotational invariance gives \(RU\) characteristic function \(x\mapsto K(\|x\|)\). Its finite Gram matrices are positive semidefinite. [Bochner’s theorem, Bingham and Parthasarathy](https://www.numdam.org/article/PSMIR_1966-1967____A1_0.pdf)

## Consequence for averaged projections

Let \(X\) be any random vector in \(\mathbb R^d\), and let \(\Theta\) be independent and uniform on the unit sphere. Conditional on \(X\), the law of \(\langle X,\Theta\rangle\) is the law of \(\|X\|U_1\). Thus, if the averaged projection has density \(f\) satisfying the stated envelope and exact moment conditions, its distance to \(g\) is \(O_{m,C}(d^{-m/2})\). Spherical vectors from the lower construction attain a matching order under the curvature condition as well. This is the averaged projection law. An assertion for a fixed direction would require additional hypotheses. Bobkov, Chistyakov and Götze use this same representation. Their Theorem 1.1 gives the four-moment upper rate in weighted total variation, since \(A=\|X\|^2/d\) satisfies \(\operatorname{Var}(\sqrt A)\le\operatorname{Var}(A)=2/d\) under fourth-moment matching. [Bobkov, Chistyakov and Götze, 2017, §1 and Theorem 1.1](https://www-users.cse.umn.edu/~bobko001/papers/2017_BCG_Zapiski_Sudakov.typical.distributions.pdf)

Older constructions also use orthogonal perturbations to preserve lower moments of spherical laws. Bagnato, Faliva and Zoia give an example in equation (10) and Section 3. The proposed advance concerns the sharp dimension dependence and examples satisfying all the stated shape constraints. [Bagnato, Faliva and Zoia (2016)](https://doi.org/10.3390/sym8080077)

## Two questions for the reader

1. **Priority.** Does a published total-variation estimate for averaged projections or spherical marginal extensions already imply the order \(d^{-m/2}\) for every fixed \(m\ge3\)? In particular, does it supply matching lower examples at every sufficiently small prescribed distance, with exact moments, a uniform Gaussian envelope and a fixed positive curvature bound?
2. **Uniform sharpness.** On page 3, does the rare atom of mass \(\kappa d^{-m/2}\), together with the signed central corrections, retain a Fourier gap of that order after smoothing while keeping the radial law positive and \(f/g\) uniformly close to one in \(C^2\)? A dependence of the allowed \(\kappa\) on \(d\) tending to zero here would compromise the claimed lower rate.

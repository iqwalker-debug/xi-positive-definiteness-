# The Xi heat endpoints in every finite Euclidean dimension

Research proof for independent review. Use the heat convention and the odd-dimensional Fourier criterion of [Paper II](Paper-II.tex). Let A_d be the parameters at which the radial profile is positive semidefinite in dimension d.

**Theorem.** A₁ is the real line. For every d≥2 there is a finite real E_d with A_d=(−∞,E_d]. Moreover E_d>E_(d+1) for every d≥2, and E_d tends to −∞. At E_d the d-dimensional spectral density vanishes at some finite radius. These assertions do not specify that radius, a rate for the endpoints, or the number of spectral zeros beyond them.

**1. Uniform positivity in the spectral tail.** For each fixed dimension and compact parameter interval J, the radial spectral density is strictly positive at all sufficiently large radii, uniformly in the sense that one radius works for all λ in J. For odd dimension 2j+1 use the signed j-th derivative in x=r² of exp(λx)H(x), where H(x)=Φ(√x). Paper II factors each signed derivative summand into a strictly positive function times its polynomial w_j(r,X;λ), with X=πn²exp(2r). The leading power in X is X^(j+2), with coefficient 2(2r)^j. This follows by induction from w₀=2X²−3X: only multiplication by 2rX increases the X-degree in the displayed tail recurrence of Paper II. All remaining coefficients are polynomials in r and λ. On r≥1 and λ in J their magnitudes are bounded by C(1+r)^N for fixed C,N,j,J. Relative to the leading term their total contribution in absolute value tends to zero uniformly for X≥π exp(2r), since any power of r divided by exp(2r) tends to zero. Thus every theta summand has the required strict sign. Differentiation termwise for finite orders follows from local normal convergence of the theta series. For even dimension integrate the adjacent odd density along one coordinate. At large projected radius all integrand radii are in the positive tail. Projection holds for the signed Schwartz densities by Fourier inversion.

**2. Admission in every fixed dimension.** Fix m. At λ=0, all the signed derivatives (−1)^j H^(j), 0≤j≤m, are strictly positive on a common tail by step 1. For λ=−c with c>0 the signed derivative of order m of exp(−cx)H, divided by exp(−cx), is the sum of binomial(m,j)c^(m−j)(−1)^j H^(j). It is positive on this tail for every c>0. On the remaining compact interval its leading coefficient H has a strictly positive minimum and every other coefficient is bounded. A single sufficiently large c gives positivity there as well. The odd criterion admits −c in dimension 2m+1, and restriction gives admission in every smaller dimension. Parameter downward closure is Paper II's all-dimensional lemma. Each A_d is closed by continuity of every finite Gram form.

**3. Finite upper endpoints, including D2.** A₁ is the real line by Bochner. If A₂ were unbounded above, downward closure would make it the real line. For each λ the radial spectral probability in the plane would have first marginal ρ_λ. Write Z=∫exp(λu²)Φ(u)du. For radius R, rotational invariance gives first-coordinate moments Z′/Z=E[R²]/2 and Z″/Z=3E[R⁴]/8; both radius moments are finite since both coordinate fourth moments are finite. Hence ZZ″≥(3/2)(Z′)². It would follow that Z^(−1/2) is positive, strictly decreasing and concave on the whole real line. Its tangent at zero has negative slope and eventually becomes negative, a contradiction. Thus E₂ is finite and dimension restriction bounds all E_d above. Step 2 and closedness give the claimed half-lines.

**4. Strict separation and finite-radius contact.** Put λ₀=E_(d+1). Its spectral density in dimension d+1 is nonnegative everywhere and strictly positive on a tail by step 1. Integrating over one coordinate makes the density in dimension d strictly positive at every finite radius. The d-dimensional density is jointly continuous in radius and λ: on each compact λ interval, the heat-weighted theta density and its derivatives have uniform Schwartz bounds. Fourier transformation and radial lifting of the resulting even Schwartz profile give uniform Schwartz bounds in the fixed dimension as well. Step 1 provides a common tail radius on a parameter neighborhood of λ₀. On the complementary compact ball the strictly positive minimum persists on a possibly smaller parameter neighborhood. Thus some λ>λ₀ belongs to A_d. This proves strict separation. The same compactness argument at E_d itself shows that the d-dimensional density must vanish at some finite radius; otherwise E_d could be increased.

**5. No common parameter.** If a fixed λ were admissible in every dimension, the odd-dimensional criterion at every derivative order would make g(x)=exp(λx)Φ(√x) completely monotone. Bernstein's theorem would give g(x)=∫exp(−tx)dμ(t) for a nonzero positive measure. Some finite T has μ([0,T])>0, giving an exponential lower bound. The theta series instead gives exp(Mx)g(x)→0 for every finite M: for large r, absorb the polynomial X_n(2X_n−3) into exp(X_n/2) and bound the remaining sum by a constant times exp(−π exp(2r)/2), with the exp(r/2) prefactor. This contradiction rules out a common parameter. The decreasing sequence of finite endpoints must therefore tend to −∞.

Every finite d≥2 is the exact maximum admissible dimension for λ in (E_(d+1),E_d]; dimension one occurs for λ>E₂. For fixed λ there is always a finite maximum. Paper I's cutoff at λ=0 is a particular case of the notion of maximum; its numerical dimension requires Paper I's separate proof.

The structural proof uses [Bernstein's theorem](https://www.tropp.caltech.edu/notes/Tro22-Matrix-Analysis-LN.pdf) and the analytic lemmas in Paper II. The [single-crossing argument](xi-one-crossing-bands.md) requires further shape estimates on each band. No all-dimensional single-crossing assertion or priority claim is made here.

## Additional strict enclosures

The existing projection and heat-interpolation tests were run in six further dimension pairs. The degree-120 spatial Taylor remainder became inconclusive at D46. The successful configuration combined spatial degree 168, degree 70 in the real-axis origin expansion, and tighter contour integration tolerances. The replay establishes the signs for this combined configuration. Across [the original 18 pairs](band-replay.txt) and [six additional pairs](d46-d57-replay.txt), the edge inequalities combine with the [interpolation proof](xi-one-crossing-bands.md#interpolation-argument) to give one strictly outward-moving zero on 24 full parameter intervals. Run d10_spectral_global.py with the pinned requirements. The results below require the analytic lemmas; the Arb replay tests their numerical hypotheses.

| Dimension | Lower | Upper |
|---:|---:|---:|
| 46 | -43.97692186 | -43.97692185 |
| 47 | -45.20881545 | -45.20881544 |
| 48 | -46.44083590 | -46.44083589 |
| 49 | -47.67296419 | -47.67296418 |
| 50 | -48.90518327 | -48.90518326 |
| 51 | -50.13747784 | -50.13747783 |
| 52 | -51.36983415 | -51.36983414 |
| 53 | -52.60223985 | -52.60223984 |
| 54 | -53.83468386 | -53.83468385 |
| 55 | -55.06715619 | -55.06715618 |
| 56 | -56.29964787 | -56.29964786 |
| 57 | -57.53215084 | -57.53215083 |

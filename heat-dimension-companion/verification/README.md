# Companion manuscript verification

Lean 4.28.0, Mathlib commit `6dc31c12d6ffdc9a63ebddee67264ea348cc06f8`, and Michael R. Douglas’s Bochner formalization at commit `3576537112413586da071d1aaf450fd109abe92d`. The expanded replay builds the following files from source and prints the axiom dependencies of the principal results.

| File | Verified statement |
| --- | --- |
| HeatChecks | All-order Rodrigues identity for the real derivative of the quartic weight, stability of positivity on a compact interval plus a common tail, and the endpoint escape implication. |
| HermiteRoots | Constructs the largest physicists’ Hermite zero at every positive order, proves its neighboring sign interval, and deduces the exact signed-derivative threshold, the translated zero between successive thresholds and a parameter-uniform positive tail. |
| HermiteScale | Proves the largest Hermite zero of order m divided by √(2m) tends to 1. For an antitone endpoint sequence with the stated odd endpoints it proves the full limit E_d/√d → −2. |
| RadialWalk | Integrates the signed lift −p′/π over a two-dimensional plane, recovering p pointwise under the stated differentiability, decay and integrability hypotheses. |
| FourierGram | A finite positive spectral measure produces nonnegative real cosine Gram forms. |
| AnalyticBridges | Strict positivity of an integrable line marginal from positivity on a tail, strict endpoint separation under a marginal identity and a spectral upper bound, finite-radius contact at a maximal admissible parameter with a common positive tail, and an exponential lower bound for the Laplace transform of any nonzero finite positive measure with the required integrable exponentials. |
| XiDecay | For the concrete Xi theta series, Gaussian-weighted decay of every fixed heat tilt and exclusion of a nonzero finite positive Laplace representation. |
| SpectralSign | For a continuous integrable real density on a complete second-countable real inner-product space, with a base measure positive on nonempty open sets, its transform has a finite positive representing measure exactly when the density is everywhere nonnegative. The proof compares the Fourier transforms of the positive and negative parts. |
| RadialSpectrum | A reflection preserves Euclidean volume and takes one equal-length frequency to the other. Equality of a radial signed transform with a proposed radial profile follows from equality on a single axis. |
| QuarticSpectrum | For every order and heat parameter, a Gaussian bound gives integrability of the Hermite spectral numerator in any finite dimension. |
| QuarticMarginal | Integrating over each pair of transverse coordinates gives the previous-order numerator times π. Iteration proves the complete axis identity with its normalization and gives the exact odd-dimensional endpoint for finite positive spectral representation. |
| QuarticDimension | Projection makes the concrete spectral parameter sets nested. Their odd-dimensional sets are exactly the stated half-lines, and their suprema divided by √d tend to −2 over all dimensions. Below and at each odd endpoint every finite real Gram form of the normalized kernel is nonnegative. |
| QuarticGramCutoff | For each odd dimension at least three, the normalized quartic kernel has nonnegative real finite Gram forms exactly on the closed half-line ending at minus twice the largest physicists’ Hermite zero. Every larger heat parameter admits a finite point configuration and real coefficients with strictly negative quadratic form. |

The reverse implication uses [Douglas’s finite-dimensional Bochner theorem](https://github.com/mrdouglasny/bochner/blob/3576537112413586da071d1aaf450fd109abe92d/Bochner/Main.lean). The replay compiles the three upstream source modules. The companion proves normalization at zero and decomposes a complex Gram form into the sum of its real and imaginary coefficient forms. Bochner then gives a positive measure, so the established spectral cutoff applies. The witness theorem is existential. The all-dimensional limit concerns suprema.

The general theorem still requires the concrete spectral construction for the general class of densities, the spherical marginal law for downward closure, finite endpoint existence, and Bernstein’s representation implication. The Xi application also requires the all-order differentiated theta bounds and parameter-uniform Schwartz estimates.

Arb at 256 and 512 bits checks the quartic Hermite recurrence through order 64. For orders 2–64 it brackets the largest zero using strict signs, classical interlacing, and an independent coefficient formula from the exponential Taylor series. Order one has its root exactly at zero. A separate two-dimensional projected-origin integral is positive at λ=0 and negative at λ=2. The two signs alone do not determine an exact even-dimensional endpoint. The highest Xi pair from the manuscript was separately replayed at 768 and 1024 bits.

## Replay

Use the pinned Mathlib revision and its Lean toolchain. Populate the Mathlib cache before running the verification script. The second argument is optional and accepts an existing checkout of the pinned Bochner revision. Without it, the script fetches that revision into its temporary build directory.

```sh
git -C /path/to/mathlib checkout 6dc31c12d6ffdc9a63ebddee67264ea348cc06f8
(cd /path/to/mathlib && lake exe cache get)
/path/to/verification/replay-lean.sh /path/to/mathlib
```

The script compiles the upstream and companion sources into one fresh output directory. It checks that both final quartic Gram declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The earlier Lean 4.24 spectral-only replay is preserved in [commit 552d6bc](https://github.com/iqwalker-debug/xi-positive-definiteness-/tree/552d6bc6114e1c1fe06eb12b3fc494cd0464049a/heat-dimension-companion/verification).

With Python 3.12 and python-flint==0.9.0 installed, run `python quartic_arb.py` with assertions enabled. For the Xi replay use the repository's paper-ii requirements, then run from paper-ii:

```python
from d10_spectral_global import check_global
for bits in (768, 1024):
    check_global(bits, 56, odd_edge=True)
    check_global(bits, 56)
```

The replay text files record the original runs and the expanded Lean build. The two precision settings in each replay use the same algorithms.

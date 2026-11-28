# Companion manuscript verification

Lean 4.24.0, Mathlib commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The expanded replay builds the following files from source and prints the axiom dependencies of the principal results.

| File | Verified statement |
| --- | --- |
| HeatChecks | All-order Rodrigues identity for the real derivative of the quartic weight, stability of positivity on a compact interval plus a common tail, and the endpoint escape implication. |
| HermiteRoots | Constructs the largest physicists’ Hermite zero at every positive order, proves its neighboring sign interval, and deduces the exact signed-derivative threshold, the translated zero between successive thresholds and a parameter-uniform positive tail. |
| HermiteScale | Proves the largest Hermite zero of order m divided by √(2m) tends to 1. For an antitone endpoint sequence with the stated odd endpoints it proves the full limit E_d/√d → −2. |
| RadialWalk | Integrates the signed lift −p′/π over a two-dimensional plane, recovering p pointwise under the stated differentiability, decay and integrability hypotheses. |
| FourierGram | A finite positive spectral measure produces nonnegative real cosine Gram forms. |
| AnalyticBridges | Strict positivity of an integrable line marginal from positivity on a tail, strict endpoint separation under a marginal identity and a spectral upper bound, finite-radius contact at a maximal admissible parameter with a common positive tail, and an exponential lower bound for the Laplace transform of any nonzero finite positive measure with the required integrable exponentials. |
| XiDecay | For the concrete Xi theta series, Gaussian-weighted decay of every fixed heat tilt and exclusion of a nonzero finite positive Laplace representation. |

The quartic derivative threshold and extreme-zero asymptotic hold at all orders in Lean. Identifying that threshold with admission of the radial Fourier kernel still requires the Fourier criterion. For the general theorem the concrete spectral identification and its converse, the spherical marginal law needed for downward closure, finite endpoint existence, and the Bernstein representation implication are external. For Xi, the all-order differentiated theta bounds and parameter-uniform Schwartz estimates are also external. The plane marginal and Gram theorems establish individual steps in the Fourier argument.

Arb at 256 and 512 bits checks the quartic Hermite recurrence through order 64. For orders 2–64 it brackets the largest zero using strict signs, classical interlacing, and an independent coefficient formula from the exponential Taylor series. Order one has its root exactly at zero. A separate two-dimensional projected-origin integral is positive at λ=0 and negative at λ=2. The two signs alone do not determine an exact even-dimensional endpoint. The highest Xi pair from the manuscript was separately replayed at 768 and 1024 bits.

## Replay

From the pinned Mathlib checkout, install its Lean toolchain and run `lake exe cache get` to populate compiled dependencies. Run the following with Lake on the search path. The script checks the Mathlib commit, uses a fresh output directory and puts that directory first when resolving project imports.

```sh
/path/to/verification/replay-lean.sh /path/to/mathlib
```

With Python 3.12 and python-flint==0.9.0 installed, run `python quartic_arb.py` with assertions enabled. For the Xi replay use the repository's paper-ii requirements, then run from paper-ii:

```python
from d10_spectral_global import check_global
for bits in (768, 1024):
    check_global(bits, 56, odd_edge=True)
    check_global(bits, 56)
```

The replay text files record the original runs and the expanded Lean build. The two precision settings in each replay use the same algorithms.

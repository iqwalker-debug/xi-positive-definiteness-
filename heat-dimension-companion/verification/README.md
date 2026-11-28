# Companion manuscript verification

Lean 4.24.0 and Mathlib commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7 checked eight declarations. The all-order Rodrigues identity uses the actual real derivative of exp(−x²+λx). The Hermite convention is fixed by its differential recurrence. The quartic sign endpoint theorem takes the right-hand positivity and immediately preceding negative interval as hypotheses; the moving-zero implication takes the relevant uniqueness as a hypothesis. The order-two case derives the sign threshold −√2 without any Hermite-root hypothesis. The compact-plus-tail lemma proves stability of strict positivity from joint continuity, positivity at one parameter, and uniform tail positivity nearby. The endpoint-limit lemma assumes monotonicity and exclusion of a common lower bound. All listed declarations use only the standard propext, Classical.choice and Quot.sound axioms.

Arb at 256 and 512 bits checks the quartic Hermite recurrence through order 64. For orders 2–64 it brackets the largest zero using strict signs, classical interlacing, and an independent coefficient formula from the exponential Taylor series. Order one has its root exactly at zero. A separate two-dimensional projected-origin integral is positive at λ=0 and negative at λ=2. The two signs alone do not determine an exact even-dimensional endpoint. The highest Xi pair from the manuscript was separately replayed at 768 and 1024 bits.

The radial Fourier criterion, sphere-mixture downward closure, Hermite interlacing and extreme-zero asymptotics, the Bernstein representation argument, and the Xi analytic tail proof remain external mathematical inputs. These runs do not provide end-to-end formal verification of the paper.

## Replay

From a Mathlib checkout at the commit above, with its pinned Lean toolchain installed, execute the following. Replace the final path with the location of this directory.

```sh
lake exe cache get Mathlib/Analysis/Calculus/Deriv/Polynomial.lean Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean Mathlib/Tactic/Linarith.lean Mathlib/Tactic/Ring.lean Mathlib/Analysis/Calculus/Deriv/Pow.lean
lake env lean /absolute/path/to/verification/HeatChecks.lean
```

With Python 3.12 and python-flint==0.9.0 installed, run `python quartic_arb.py` with assertions enabled. For the Xi replay use the repository's paper-ii requirements, then run from paper-ii:

```python
from d10_spectral_global import check_global
for bits in (768, 1024):
    check_global(bits, 56, odd_edge=True)
    check_global(bits, 56)
```

The three replay text files record these runs. The two precision settings in each replay use the same algorithms.

# Verification of the normalized radial Xi cutoff

The radial kernel with profile Re(ξ(1/2+it)/ξ(1/2)) is strictly positive definite on distinct points in dimensions 1 through 9. A finite Gram witness in dimension 10 rules out positive semidefiniteness there and in all higher dimensions.

## Lean and Arb boundary

- `GenesisTidalMellin.strict_d9` has no numerical enclosure hypotheses. It uses the exact Xi cosine identity, an integrable density positive almost everywhere, direct theta-series sign proofs, and the linear independence of distinct exponential characters.
- `GenesisTidalMellin.strict_cutoff_of_arb` combines the D9 theorem with the exact D10 witness algebra. Its two hypotheses are the lists of pointwise upper enclosures of the 294 retained and 445 remaining finite shell contributions. Lean checks the summation, negativity, and propagation to higher dimensions.
- Arb and Acb establish those enclosure hypotheses externally. At 192 and 256 bits the workflow re-evaluates all 739 nonzero shell contributions and compares the rounded upper bounds with the exact Lean table. It also runs an aggregate finite-sum check and replays both D9 tables as an independent cross-check of the analytic signs.

## Reproduce

Run the Mathematical Verification workflow on the pinned source. The lean-evidence artifact gives the compiled theorem and axiom audit. The two Arb evidence artifacts include the D9 bounds, the D10 row tables, and the aggregate D10 replay.

The formal statement uses real coefficient vectors. The kernel is real and symmetric, so positive definiteness for complex coefficients follows by applying the real quadratic form to the real and imaginary parts separately.

## One-moment alternative for d ≥ 10

`GenesisXiMoment.strict_cutoff_of_moment` proves the same cutoff with a single external hypothesis instead of the 739 shell bounds: ∫₀^∞ r⁹ F(r) dr < 0 for the normalized profile F = Ξ/Ξ(0).

- Lean (`XiMoment.lean`, `XiExclusion.lean`): an integrable, continuous, positive semidefinite radial kernel on ℝᵈ has nonnegative (d−1)-th radial moment (averaging over n samples, ball limit, polar coordinates); the Xi profile is continuous and O(t⁻¹²) by twelve integrations by parts of the exact theta-cosine identity, hence integrable on ℝ¹⁰. No numerical input.
- Arb (`certify_m9.py`, 192 and 256 bits): ∫₀^100 t⁹ Ξ(t) dt ∈ [−38418494.1145802 ± 5e-8], analytic tail ≤ 2.97e-10 beyond 100 (Stirling remainder bound from DLMF §5.11(ii), elementary ζ bound), Ξ(0) > 0. Hence M₉ ≈ −77282012.34 < 0.
- The identification of Arb's ξ(1/2+it) with Lean's `completedXi` uses the standard formula ξ(s) = ½ s(s−1) π^(−s/2) Γ(s/2) ζ(s) (`completedXi_eq`); this link is not machine-checked.

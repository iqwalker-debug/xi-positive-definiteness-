# Prescribed dimension cutoffs in every Schwartz neighborhood of a Gaussian

Ian Walker · General Dimension Theory · Paper IX, Theorem 5.1 · Preprint v1.0 · 3 December 2026

[Read the four-page proof](Theorem-5-1.pdf) · [LaTeX](Theorem-5-1.tex) · [Lean source](lean/PaperIX.lean) · [Printed definitions and axioms](Lean-output.txt)

For each finite dimension D ≥ 1 and finite moment order K, a single sequence of positive even analytic Schwartz probability densities approaches the variance-1/2 Gaussian in uniform relative error and every Schwartz seminorm. The cosine transforms are radially positive definite exactly through D. All moments through max(K, 2) agree exactly. For D ≥ 3 the densities can also retain any prescribed lower bound η between 0 and 2 on the negative second derivative of the log density.

This is a standalone preprint about the moving perturbation construction. The earlier fixed-distance Paper IX preprint has a different statement. The reference number 5.1 follows the research dossier. Mathematical development and manuscript preparation were AI-assisted. Priority and external peer review remain open.

## Reproduce

With Bash, Git, elan and network access, run the following from the extracted directory on Linux. The complete proof file includes the supporting Paper IX declarations.

```sh
sha256sum -c SHA256SUMS
bash lean/verify.sh
```

Lean and Mathlib use v4.35.0. Build the manuscript with pdflatex twice. The proof checks the proposition PaperIX.Theorem51.Theorem_5_1 via the declaration PaperIX.Theorem51.theorem_5_1. The final print commands expose the quantifiers and the finite real quadratic form, and the check requires precisely propext, Classical.choice and Quot.sound.

## Verification record

- [Public theorem replay, run 5](https://github.com/iqwalker-debug/xi-positive-definiteness-/actions/runs/47264665516) passed for commit 00f333acdfc8d8b92846fb3ed068084cead115dd. Lean source Git blob c5624baf8c521b4484c0f0a878e64c9ecc59b7cb.
- [Companion replay, run 4](https://github.com/iqwalker-debug/xi-positive-definiteness-/actions/runs/47264665490) passed separately. Its finite Arb checks cover companion examples only.
- The signed spectral density is derived in paperIX_full_cosine_representation. See signed_cosine_pointwise_necessity for the reverse sign test, corrected_moments for the moment identities, generic_case for dimensions 1, 2 and at least 5, and exceptional_case for 3 and 4.
- A successful build verifies the formal proposition. The correspondence between prose and formal definitions remains open to independent review.

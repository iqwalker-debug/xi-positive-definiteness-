# Gaussian moment matching and the largest admissible dimension

**Ian Walker · Paper IX · Research preprint · 1 December 2026**

[Read the paper (PDF)](Paper-IX.pdf) · [Read the two main theorems and proofs (5 pages)](Paper-IX-Theorems-1-2.pdf) · [Questions for a specialist](SPECIALIST-QUESTIONS.md) · [LaTeX source](Paper-IX.tex)

How high can the dimension of a rotationally invariant probability model be if its one-dimensional marginal matches Gaussian moments but has a specified positive distance from the Gaussian? For fixed moment order 2m, the paper gives matching upper and lower bounds of order r^(−2/m) as the total variation distance r tends to zero. The class consists of even, positive, real-analytic Schwartz densities under a fixed Gaussian envelope and fixed positive lower log-concavity bound. The lower construction attains every sufficiently small prescribed distance. For deterministic relative moment errors up to ε, including error in the variance, the sharp worst-case TV discrepancy in an admissible dimension d has order d^(−m/2)+ε.

The four-moment upper rate already follows from Theorem 1.1 of Bobkov, Chistyakov and Götze. The paper proposes a sharp higher-order law with matching regular examples. Independent specialist review of the proof and priority remains open. [Closest published estimate](https://doi.org/10.1007/s10958-019-04244-7)

## What has been verified

| Claim | Evidence supplied here |
| --- | --- |
| Sharp dimension law, comparison of envelope assumptions, and bound for approximate moments | Written analytic proofs on pages 1–5 |
| Geometry of weighted orthogonal shells and strict exclusion | Lean 4.35.0 checked `PaperIX.orthogonal_shell_energy_nonneg` and `PaperIX.orthogonal_probe_excludes` |
| Six- and eight-moment examples | Exact rational checks and native Arb enclosures in five dimensions for each order, at 192 and 256 bits |
| Other witness examples | Archived raw searches, Gaussian controls, and independent finite Gram-form calculations |

This is an AI-assisted working paper. The universal analytic results have written proofs. The Lean declarations cover the specified finite geometry. A journal peer-review decision is outstanding.

## Reproduce the checks

From this folder, use Python 3.9 or later with assertions enabled.

```sh
python3 -I numerical/replay.py
python3 -I companion/replay.py
```

For the native interval replay, install python-flint 0.8.0 in your Python environment and run:

```sh
python3 -I numerical/hierarchy_arb.py
python3 companion/checks/witness_interval.py --backend arb
```

For Lean, use elan and the supplied Lean/Mathlib v4.35.0 configuration:

```sh
cd lean
lake update
lake exe cache get
lake env lean PaperIX.lean
```

The [verification folder](verification/) contains native reference enclosures, the axiom reports and an offline replay transcript. The [companion papers](companion/) supply the earlier results cited in the manuscript. [SHA256SUMS](SHA256SUMS) lists the files in the portable distribution. The typeset papers preserve the mathematical content of the checked research revision `168a8dbcd0830ab6d94e0bd0a9a97d05e31efec9`. Companion links have been adapted for this distribution.

When citing this version, use Ian Walker, *Gaussian moment matching and the largest admissible dimension*, Paper IX, research preprint, 1 December 2026, and the public Git commit identifier.

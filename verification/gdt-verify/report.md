---
type: "report"
title: "Local Lean verification of General Dimension Theory results"
owner: "Chief of Staff"
status: "DONE for this pass, 6 Dec 2026, about 11:15 PM to 11:35 PM CT. Nothing written to GitHub."
---
# Local Lean verification: what is now machine-checked on this box

Ian's order (typed 11:15 PM CT, 6 Dec 2026): "Now lean verify unverified things yourself". Source map: [../map.md](../map.md). Folder contract: [CONTEXT.md](CONTEXT.md).

## Toolchain and baseline
- Lean `leanprover/lean4:v4.35.0` (elan), Mathlib `v4.35.0` at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, the same revision as the repo's CI run 47264665516. Mathlib came from `lake exe cache get` (9031 files); nothing in Mathlib was built from source.
- **Baseline PASSED.** `xi/PaperIX.lean` (sha256 `4eb9d6cb…`, byte-identical to the fetched branch `paper-ix/theorem-5-1-v1` copy, 6074 lines) rebuilt locally in 34 s: `'PaperIX.Theorem51.theorem_5_1' depends on axioms: [propext, Classical.choice, Quot.sound]`. This confirms the CI result independently.
- Whole package rebuilt (`lake build GDTVerify XiReplay`, log `axioms-audit.log`): 253 `#print axioms` reports (52 new, 201 from PaperIX and Consequences), every one only `propext, Classical.choice, Quot.sound`. Grep finds no `sorry`, `admit` or `axiom` in the new files. The only "admit" hits in `xi/PaperIX.lean` are the identifier `hadmit`.

## Tags
- VERIFIED: the paper's statement as written is proved. Inputs that the paper itself treats as modelling assumptions are listed in the notes.
- VERIFIED-SPECIAL-CASE: proved after one named analytic step is taken as a hypothesis. The exact step is named.
- PARTIAL: some lemmas of the proof are proved; the missing ones are named.
- BLOCKED: not attempted, or not possible here; the reason is given.

## Results
| # | Result | Source (version) | Tag | Lean declaration | file:line | Axioms | Notes |
|---|---|---|---|---|---|---|---|
| 0 | Theorem 5.1 (baseline) | Paper IX v1.0, 3 Dec | VERIFIED (local replay) | `PaperIX.Theorem51.theorem_5_1` | xi/PaperIX.lean:6051 | std 3 | Same result as CI. Prose-to-Lean correspondence still for a specialist reader |
| 1 | Cor 8.1 no local promotion (D ≥ 3) | v1.2 draft, 4 Dec; `Consequences.lean` blob 150c7187 | VERIFIED (local replay) | `PaperIX.Theorem51.no_promotion`, `combined` | xi/Consequences.lean:14, :185 | std 3 | Was PARTIAL (no CI). Only the 3-line header was adapted (`module`/`public import` to `import PaperIX`) because the published PaperIX is not a module; all proofs are byte-identical |
| 2 | Cor 8.2 at least N negative directions in D+1 | v1.2 draft | VERIFIED (equivalent form) | `PaperIX.Theorem51.unbounded_index` | xi/Consequences.lean:165 | std 3 | Lean states an N-dimensional negative-definite block. "N negative eigenvalues" follows by Courant–Fischer, which is not itself in the Lean statement |
| 3 | Horizon D < 3+√(3/δ) | EJS radial-LP section, Th E proof | PARTIAL (all algebra and the assembled sphere step are proved) | `ejs_horizon`, `sphere_step_tv`, `beta_recursion`, `xm_lt`, `tv_bound`, `q_mono_two`, `overlap_tv`, `Im_lt`, `margin_le_sup_dist` | GDTVerify/Horizon.lean:292, :203, :39, :85, :91, :147, :161, :70, :267 | std 3 | Proved: (I_{m+2}/I_m)² = (m+2)³/(m(m+3)²) = 1+x_m (Gamma form of B); x_m < 3/m²; 2(1−(1+x)^{-1/2}) ≤ x; q_m ≤ q_{m+2}; overlap ⇒ TV ≤ x_m; separation (1); δ < 3/(D−3)² ⇒ D < 3+√(3/δ). Hypotheses: ∫q_m = I_m (Beta integral), the fact that q_m/I_m is the density of √m·U₁, and the radius-mixing step that turns TV into a uniform cosine error, all used as `δ ≤ x_{D−3}`. (Sphere measure is thin in Mathlib.) |
| 4 | Integer stopping rule M = 3+z ≥ 3+√(3/δ), M = O(δ^{-1/2}) | EJS Th E proof | VERIFIED | `ejs_stopping_rule` | GDTVerify/Horizon.lean:308 | std 3 | Explicit constant: M < 4+√(6/δ) |
| 5 | Horizon D ≤ 4+8/δ, cap M_δ = ⌊4+8/δ⌋+1 | manuscript (practical radial LP), Th E | VERIFIED-SPECIAL-CASE | `manuscript_horizon`, `manuscript_cap` | GDTVerify/Horizon.lean:355, :371 | std 3 | Diaconis–Freedman (external theorem, TV ≤ 8/(D−4)) is a hypothesis |
| 6 | The two horizons agree | inconsistency 7 in map.md §5 | VERIFIED | `ejs_sharper` | GDTVerify/Horizon.lean:379 | std 3 | 3+√(3/δ) < 4+8/δ for every δ > 0, so EJS is strictly sharper and both hold |
| 7 | Elementary horizon 18/δ | manuscript l. 280-283 | VERIFIED-SPECIAL-CASE | `tv_eighteen`, `horizon_eighteen` | GDTVerify/Margin.lean:91, :110 | std 3 | Proved: 2(e^{9/(2d)}−1) ≤ 18/d for d ≥ 9, and the implication d ≤ 18/δ. The 9/(2d) density-ratio bound is a hypothesis |
| 8 | ⌈log₂ M⌉ decisions identify min(D,M) | EJS Cor D | VERIFIED (decision count) | `GDT.BinarySearch.identify_capped`, `bisect_spec` | GDTVerify/BinarySearch.lean:64, :32 | std 3 | Correct nested decisions are assumed. That one concentration event makes all decisions correct is statistical and is not formalized |
| 9 | Full label incl. ∞ with no user bound | EJS Th E proof | VERIFIED-SPECIAL-CASE | `GDT.Chain.recover_finite`, `recover_infinite` | GDTVerify/Chain.lean:25, :41 | std 3 | On the concentration event, with comparator hypothesis: returns D exactly (or the cap for ∞) in ≤ ⌈log₂ M⌉ steps, M < 4+√(6/δ) |
| 10 | Minimax error 1 − 1/M | Part II, 30 Nov | VERIFIED-SPECIAL-CASE | `GDT.Minimax.minimax_identical` | GDTVerify/Minimax.lean:95 | std 3 | Exact for any randomized rule once the M laws are identical. That they are identical (5.1-type construction) is not formalized |
| 11 | Success ≤ 1/J (exact adaptive) | Randomized v6 Th 1, 4 Dec | VERIFIED-SPECIAL-CASE | `exists_success_le`, `limit_success_le`, `uniform_success` | GDTVerify/Minimax.lean:51, :110, :87 | std 3 | Transcript laws within ε ⇒ worst-case success ≤ 1/J+ε; uniform guess attains 1/J. Construction of approaching transcript laws (moving seeds, stopping policies) not formalized |
| 12 | Noisy: 1/2 and 1/(K+1) | Noisy note, 4 Dec | VERIFIED-SPECIAL-CASE | same as 11 with M = K+1 | GDTVerify/Minimax.lean:51 | std 3 | Noise ⇒ approaching laws (KL chain rule, Pinsker) not formalized. The "probability one" random-frequency claim: BLOCKED, not attempted |
| 13 | Margins of a 5.1 sequence vanish: \|Q_f−Q_γ\| ≤ ‖f−γ‖₁ | GENESIS-Connections §5-6, 4 Dec | VERIFIED | `GDT.Margin.margin_le_L1`, `kf_diff_le` | GDTVerify/Margin.lean:54, :26 | std 3 | Normalized forms (Σ\|w\| ≤ 1). The Gaussian's admissibility (Q_γ ≥ 0) is a stated input, as in the paper |
| 14 | Supplied witness: both errors ≤ exp(−Nδ²/8); N ≥ 8δ^{-2}log(1/α) | Th A / EJS l. 47 | VERIFIED | `GDT.WitnessTest.type_one`, `type_two`, `sample_size` | GDTVerify/WitnessTest.lean:68, :46, :94 | std 3 | Uses Mathlib's Hoeffding. Inputs: independent scores in [−1,1] with mean Q_f |
| 15 | K ≥ 4: infinite-capacity law is the Gaussian | manuscript l. 285-288 | VERIFIED-SPECIAL-CASE | `GDT.Margin.scale_constant` | GDTVerify/Margin.lean:66 | std 3 | EV² = s, EV⁴ = s² ⇒ V² = s a.s. Schoenberg's scale-mixture representation is a hypothesis |
| 16 | Theorem 6.1 (relative stability) | Paper IX audit Rev 2, 30 Nov | PARTIAL | `weight_integral_pi`, `weight_integral`, `leibniz_bound` | GDTVerify/SixLemmas.lean:61, :32, :138 | std 3 | Proved: 2^{-j}∫_{[0,1]^j}Πv_i^{2(j−i)} = j!/(2j)!; Leibniz ⇒ \|(Ue^{-x})^{(m)}\| ≤ C_m ε e^{-x}. Missing: the representation of U^{(j)} through u^{(2j)}, the half-order integral step, the spectral positivity conclusion |
| 17 | Theorem 6.2 (sharp order k*) | same | PARTIAL | `doubling_sum_le_four`, `kstar_even` | GDTVerify/SixLemmas.lean:127, :166 | std 3 | Proved: Σ min(s_i, 1/s_i) ≤ 4 for doubling s_i; k* bookkeeping. Missing: multiscale construction, derivative bounds, spectral perturbation (heavy analysis) |
| 18 | Th A and Th B lower bounds; Th A search rate | manuscript, EJS | BLOCKED | none | none | n/a | Needs chi-square or Le Cam for J-point mixtures, Bretagnolle–Huber, product smoothing channels. Not in Mathlib in usable form; well over 40 min |
| 19 | Th C LP polynomial bit cost | EJS §2 | BLOCKED | none | none | n/a | Mathlib has no bit-complexity model for LP |
| 20 | Cor F, Pr-5, TwoShell-1 | EJS §5, §8; TwoShellHorizon | BLOCKED (not attempted) | none | none | n/a | Need the sphere constructions. Time went to the chain items |
| 21 | Theorem 1, r^{-2/m} law | "Paper IX, Theorem 1" | BLOCKED | none | none | n/a | Statement not in the supplied files (map.md §5 item 5) |

## Statements found false or needing a fix
None of the transcribed statements failed. Small sharpenings came out of the proofs:
- The EJS "M = O(δ^{-1/2})" holds with the explicit bound M < 4+√(6/δ).
- The 6.2 doubling-sum constant 4 is proved as stated. It looks slightly loose (about 3 by hand), but that was not checked in Lean and does not matter for the theorem.
- Inconsistency 7 (two horizons) is now formally consistent (`ejs_sharper`).

## Reproduce
`cd lean-verify && lake exe cache get && lake build GDTVerify XiReplay`, using elan with the pinned toolchain. Axiom reports print during the build (`GDTVerify/Axioms.lean` lists all 52).

## Dated note, 7 Dec 2026, about 12 AM CT: blueprint and CI draft
On Ian's typed "Do it all that you recommend" (11:48 PM CT, 6 Dec; ledger DL-2026-12-06-035).
- **Blueprint:** [blueprint/](blueprint/CONTEXT.md) holds a leanblueprint `content.tex` with 29 nodes and 31 `\uses` edges from map.md section 2; `\lean`/`\leanok` follow the tags above. Graph: [blueprint/dep-graph.png](blueprint/dep-graph.png), rendered by leanblueprint 0.0.20 (plasTeX), laid out with graphviz.
- **CI:** [ci-draft/](ci-draft/CONTEXT.md) holds a lean-action workflow (build, an axiom audit over all 509 PaperIX declarations, `leanchecker` kernel replay), tested on this box: all pass. Not pushed: this box has no GitHub write path. No tags above changed.

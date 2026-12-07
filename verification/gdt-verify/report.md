---
type: "report"
title: "Local Lean verification of General Dimension Theory results"
owner: "Chief of Staff"
status: "DONE for this pass, 6 Dec 2026, about 11:15 PM to 11:35 PM CT. Nothing written to GitHub."
---
# Local Lean verification: what is now machine-checked on this box

Ian's order (typed 11:15 PM CT, 6 Dec 2026): "Now lean verify unverified things yourself". Source map: [../map.md](../map.md). Folder contract: [CONTEXT.md](CONTEXT.md).

## Toolchain and baseline
Paths `xi/`, `xi-paper-i/`, and `xi-paper-ii/` (local replay of repo branches; not included in this PR).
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
`cd verification/gdt-verify && lake exe cache get && lake build GDTVerify` (XiReplay is a local replay and is not included in this PR), using elan with the pinned toolchain. Axiom reports print during the build (`GDTVerify/Axioms.lean` lists all 52).

## Dated note, 7 Dec 2026, about 12 AM CT: blueprint and CI draft
On Ian's typed "Do it all that you recommend" (11:48 PM CT, 6 Dec; ledger DL-2026-12-06-035).
- **Blueprint:** `verification/gdt-verify/blueprint/content.tex` is a leanblueprint file with 29 nodes and 31 `\uses` edges from map.md section 2; `\lean`/`\leanok` follow the tags above. Graph source: `verification/gdt-verify/blueprint/dep-graph.dot` (rendered locally with leanblueprint 0.0.20 and graphviz; the png is not in this PR).
- **CI:** `.github/workflows/lean.yml` in this PR is a lean-action workflow (build, an axiom audit over all 509 PaperIX declarations, `leanchecker` kernel replay), tested on this box: all pass. Not pushed: this box has no GitHub write path. No tags above changed.

## Xi papers (dated section, 7 Dec 2026, about 12:10 AM CT)
Source: the files Ian attached at 11:52 PM CT, 6 Dec (no text; the standing order "Now lean verify unverified things yourself" applies). Repo checked read-only: github.com/iqwalker-debug/xi-positive-definiteness- (main and the branches listed below). Nothing was written to GitHub.

### Zip check
- `sha256sum -c SHA256SUMS` inside the zip: all 9 files OK.
- The zip's `lean/PaperIX.lean` has sha256 `4eb9d6cb…` and git blob `c5624baf8c521b4484c0f0a878e64c9ecc59b7cb`. It is byte-identical to [xi/PaperIX.lean](xi/PaperIX.lean), the copy verified above (row 0). The zip pins the same toolchain (v4.35.0) and Mathlib (v4.35.0).
- The four "Exact PD Dimension" PDFs are byte-identical copies of one file (sha256 `455a3543…`).

### Repo Lean, rebuilt locally
`xi-paper-i/` and `xi-paper-ii/` (local replay of repo branches; not included in this PR).
- Repo **main** has only 5 of the 13 Paper I Lean files (XiCutoff, XiStrict, XiProfile, ThetaSeries, ThetaJets). They import modules that are not on main, so main alone does not build.
- The branches paper-i/referee-revision-nov27, paper-ii/referee-revision-nov27, paper-iii-v2 and verification/xi-heat-consequences contain all 13 Paper I files and the 5 Paper II files (paper-ii/lean). Every blob SHA matches the local copies in [xi-paper-i/](xi-paper-i) and [xi-paper-ii/](xi-paper-ii) (git hash-object). xi-heat-consequences adds `XiHeatConsequences.lean` (blob 66492257…), copied byte-identical.
- `lake build XiVerify XiPaperI XiPaperII` exit 0, log [xiverify-build.log](xiverify-build.log): 151 axiom reports, all within {propext, Classical.choice, Quot.sound}, plus 4 "does not depend on any axioms"; no sorry.
- The branch paper/heat-dimension-endpoints has `AnalyticBridges.lean` and `FourierGram.lean`, which `import HeatChecks`. **HeatChecks is not in the repo on any branch fetched**, and code search finds nothing. Its Lean 4.28 log exists only as a local scratch file, not in this PR. Those two files cannot build here.
- Paper III: the repo (paper-iii-v2) has Python/C++ certificates and a `paper-iii-certificates.yml` workflow. It has no Lean.

### Tags
VERIFIED-IN-REPO = Lean in the repo (on a branch) and rebuilt here byte-identical. VERIFIED-LOCAL = new Lean written on this box (XiVerify/). PARTIAL / VERIFIED-SPECIAL-CASE / NOT FOUND as named. "std 3" = propext, Classical.choice, Quot.sound.

| # | Paper, result | Tag | Lean declaration | file:line | Notes |
|---|---|---|---|---|---|
| X1 | Paper I Th 1: K_d strictly PD for d ≤ 9 | VERIFIED-IN-REPO (branches) + rebuilt | `GenesisTidalMellin.strict_d9` | xi-paper-i/XiStrict.lean:127 | Unconditional, std 3. The profile is `(completedXi(1/2+it)/completedXi(1/2)).re` (AxiomDraft.lean:1137) |
| X2 | Paper I Th 1: fails at d = 10, Gram form < −0.01259636712 | PARTIAL | `strict_cutoff_of_arb`, `exact_cutoff_of_arb`, `xi_not_radialPSD_d10_of_row_bounds` | XiStrict.lean:143, XiCutoff.lean:139, D10Rows.lean:106 | Lean proves the logic. The Arb row enclosures enter as `List.Forall₂` hypotheses (external Python/Arb). leancert might discharge them; not tried |
| X3 | Paper I numeric lemmas (π, e^{2/5}, Σ9^k/k! > 8000, P8 signs) | VERIFIED-IN-REPO + rebuilt | D9DirectSigns, D9Coverage | xi-paper-i/ | Already in the repo Lean |
| X4 | Heat consequences (odd endpoint cutoff, midpoint gap, finite ceiling) | VERIFIED-IN-REPO (branch verification/xi-heat-consequences) + rebuilt | `XiHeat.odd_endpoint_cutoff`, `midpoint_gap`, `finite_ceiling` and 6 more | xi-paper-i/XiHeatConsequences.lean:36, :134, :148 | std 3. Not on main |
| X5 | Paper II Lemma 2 (downward closure), P′_m = −P_{m−1} | VERIFIED-IN-REPO (branches) + rebuilt | `heatDown`, `derivativeEndpoint` | xi-paper-ii/EndpointHeat, EndpointPolynomial | std 3 |
| X6 | Paper II Th 4 and Th 5 (brackets, A_{2m+1} = (−∞, λ_m], m ≤ 13) | PARTIAL | `bracketRoot`, `threeRegions`, `exactEndpoint`, `allBracketSigns`, `tailFactorTwo` | xi-paper-ii/ | Region logic and the sign checks on supplied coefficient boxes are proved. The theta-series enclosures are external (Python/Arb) |
| X7 | Paper II Th 3: λ1 = 9.36345246475; D5 b(0) = 5.91121963944 | NOT FOUND (in Lean) | none | none | The numbers come from Python/Arb scripts on the paper-iii-v2 branch (paper-ii/certify_*.py), not replayed here |
| X8 | Paper II referee item 3: D19 rounds to −10.97357707941 | VERIFIED-LOCAL (arithmetic only) | `XiVerify.PaperII.d19_rounding` | XiVerify/PaperII.lean:12 | The referee's 20-digit root rounds to …941, not …942. The root itself is not re-derived |
| X9 | Paper III hand class p ≡ 19 (mod 24): H(4/5) < −1/4 | VERIFIED-LOCAL | `XiVerify.PaperIII.hand_class_19_mod_24` | XiVerify/PaperIII.lean:53 | For any coefficients with \|χ n\| ≤ 1 and χ1 = 1, χ2 = χ3 = −1, χ4 = 1. The tail bound Σ_{n≥5} n(z⁵)ⁿ differs from the paper's ratio series, but the conclusion is the paper's |
| X10 | Paper III: the paper's own rational bound and ratio step | VERIFIED-LOCAL | `hand_class_paper_expression`, `ratio_step` | XiVerify/PaperIII.lean:132, :137 | The rational expression is ≈ −0.2882 < −1/4; (1+1/n)z^{2n+1} ≤ (6/5)z^{11} for n ≥ 5 |
| X11 | Paper III §3: for 0 < z ≤ 1/2, A_m(z) ≥ z − Σ_{n≥2} n z^{n²} > 0 | VERIFIED-LOCAL | `small_z_positive` | XiVerify/PaperIII.lean:93 | Proved for the full series H with any \|χ\| ≤ 1, χ1 = 1, using a geometric bound instead of 2z⁴/(1−(3/2)z⁵) |
| X12 | Paper III Th 1 count arithmetic (2^18 masks, majority 131073, 65927/131072 ≈ 50.2983%, 50.8556%, 132606+709 = 133315, 132606−1461+709 = 131854) | VERIFIED-LOCAL | `count_arithmetic` | XiVerify/PaperIII.lean:148 | The counts are consistent with each other. **The mask counts 131854, 129903 and 133315 themselves are NOT re-derived** (a 262144-mask search; `native_decide` is not allowed) |
| X13 | Paper III Prop 2 grid numerics: π(45) = 14, 45·46 = 2070, 1/(−log(1999/2000)) < 2000, exponent 35, density 1/16384 | VERIFIED-LOCAL | `prop2_grid_numerics` | XiVerify/PaperIII.lean:158 | The general Prop 2 argument is not formalized |
| X14 | Paper III examples H2339(999/1000), H20219(1437/1438) | NOT FOUND in Lean; numerical replay [R] | none | [xi-replay/paper3_examples.py](xi-replay/paper3_examples.py) | An independent 80-digit replay of the stated certificate rule (smooth n exact, other n ≤ 300 as +n z^{n²}, tail b z^{N²}/2) gives values below each printed bound by about 1e-18, and both are negative (−0.8757, −2.3701). This is not interval arithmetic |
| X15 | Quartic: Rodrigues (−1)^m g^{(m)} = H_m(x − λ/2) g, g = e^{−x²+λx}, every m | VERIFIED-LOCAL | `XiVerify.Quartic.rodrigues` | XiVerify/Quartic.lean:34 | Physicists' H_m via H_{m+1} = 2X H_m − H_m′ |
| X16 | Quartic: E3 = 0, E5 = −√2, E7 = −√6 | VERIFIED-SPECIAL-CASE | `E3`, `E5`, `E7` | XiVerify/Quartic.lean:78, :85, :103 | The odd-dimension criterion (density ∝ (−1)^m g^{(m)} ≥ 0 on x ≥ 0) is the input `OddOk`. The general m (largest Hermite zero) and E_d/√d → −2 are not formalized. Ian's Lean 4.28 `quartic_gram_iff` is not in the repo |
| X17 | Sextic Freud Th 4: a = 24^{-1/3}, E5(τ) = −√(−2τ) (τ ≤ −3a), −τ²/3 − 9a² (τ ≥ −3a); contact at x = max(0, τ/3 + a); E5(0) = −9a² | VERIFIED-SPECIAL-CASE | `XiVerify.Sextic.theorem4_endpoint`, `theorem4_contact`, `tau_zero` (general form `endpoint_iff_general`) | XiVerify/Sextic.lean:96, :101, :114, :31 | The exact iff, given the d = 3 and d = 5 sign conditions as the criterion `D5ok`. "Unique" contact is not formalized |
| X18 | 588a Th 1 (finite endpoints E_d decrease strictly to −∞), Paper III Th 1 part 2 (four points certify ≤ 129903) | NOT FOUND / BLOCKED | none | none | Needs Fourier uniqueness, Bernstein, and a mask search. Over the 40-minute budget |

### Paper II referee report (25 Nov) against the 27 Nov draft
1. Theorem 4 certificate (P′_m < 0 over the whole bracket): **fixed** (Th 4 proof and §5). The direct Arb check of the integer Cauchy radius is **not explicitly mentioned** in the draft text (unclear).
2. Theorem 5 quantifier (only the derivative bound is uniform in λ): **fixed**.
3. D19 = −10.97357707941: **fixed** in Table 1; the rounding is confirmed in Lean (X8).
4. Literature: Csordas Open Problem 4.14 wording, Csordas–Varga pp. 175–198, and the Claude/ChatGPT disclosure: **fixed**.
- Open, as the referee noted and the draft agrees: downward closure in even dimensions, the even endpoints, and Conjecture 6 (m ≥ 14).

### False statements
None found. Every statement checked held as written. Two proofs use a different but valid tail bound (X9, X11).

### Reproduce
`cd verification/gdt-verify && lake exe cache get && lake build XiVerify` (XiPaperI and XiPaperII are local replays and are not included in this PR). The axiom reports are in the build output.

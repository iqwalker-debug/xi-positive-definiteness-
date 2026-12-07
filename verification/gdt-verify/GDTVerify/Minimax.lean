import Mathlib

/-!
# Decision-theoretic core of the "no margin" lower bounds

Sources (Ian Walker):
* Unified dossier / handoff Part II (30 Nov): "exact randomized minimax error is 1 - 1/M
  (uniform guessing attains it)" when finite fixed information gives identical laws.
* Randomized Cutoffs v6 (4 Dec), Theorem 1: best worst-case success for J finite cutoffs is
  1/J; "transcript laws can be made to approach each other".
* Noisy-Cutoff-Referee-Note (4 Dec): 1/2 for one finite label versus ∞, and 1/(K+1) for
  K finite labels plus ∞.

What is formalized: once the observation (transcript) laws `P i` of the `M` hypotheses are
within `ε` of a common law `P₀` on every [0,1]-valued test, ANY randomized decision rule has
worst-case success at most `1/M + ε`, and uniform guessing attains exactly `1/M`. With
identical laws (ε = 0) the minimax success is exactly `1/M` and the minimax error `1 - 1/M`.
What is NOT formalized: the existence of the approaching (or identical) transcript laws, which
comes from the Theorem 5.1 seeds and analytic continuity arguments in those papers.
-/

namespace GDT.Minimax

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A randomized decision rule on `M` labels: measurable, nonnegative weights summing to 1. -/
structure Rule (M : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  π : Fin M → Ω → ℝ
  meas : ∀ i, Measurable (π i)
  nonneg : ∀ i ω, 0 ≤ π i ω
  sum_one : ∀ ω, ∑ i, π i ω = 1

lemma Rule.le_one {M : ℕ} (r : Rule M Ω) (i : Fin M) (ω : Ω) : r.π i ω ≤ 1 := by
  rw [← r.sum_one ω]
  exact Finset.single_le_sum (fun j _ => r.nonneg j ω) (Finset.mem_univ i)

lemma Rule.integrable {M : ℕ} (r : Rule M Ω) (μ : Measure Ω) [IsFiniteMeasure μ] (i : Fin M) :
    Integrable (r.π i) μ := by
  refine Integrable.of_bound (r.meas i).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall (fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (r.nonneg i ω)]
  exact r.le_one i ω

/-- Success probability of rule `r` under hypothesis `i`. -/
noncomputable def success {M : ℕ} (P : Fin M → Measure Ω) (r : Rule M Ω) (i : Fin M) : ℝ :=
  ∫ ω, r.π i ω ∂(P i)

/-- **Approaching laws ⇒ worst-case success ≤ 1/M + ε.** -/
theorem exists_success_le {M : ℕ} (hM : 1 ≤ M) (P : Fin M → Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] (P₀ : Measure Ω) [IsProbabilityMeasure P₀] (ε : ℝ)
    (hTV : ∀ i (h : Ω → ℝ), Measurable h → (∀ ω, 0 ≤ h ω ∧ h ω ≤ 1) →
      |∫ ω, h ω ∂(P i) - ∫ ω, h ω ∂P₀| ≤ ε)
    (r : Rule M Ω) : ∃ i, success P r i ≤ 1 / M + ε := by
  have hsum0 : ∑ i, ∫ ω, r.π i ω ∂P₀ = 1 := by
    rw [← integral_finsetSum _ (fun i _ => r.integrable P₀ i)]
    simp [r.sum_one]
  have hle : ∀ i, success P r i ≤ ∫ ω, r.π i ω ∂P₀ + ε := by
    intro i
    have := hTV i (r.π i) (r.meas i) (fun ω => ⟨r.nonneg i ω, r.le_one i ω⟩)
    unfold success
    linarith [(abs_le.mp this).2]
  by_contra hcon
  push Not at hcon
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM
  have h1 : ∑ i : Fin M, (1 / (M:ℝ) + ε) < ∑ i, success P r i := by
    have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact Finset.sum_lt_sum_of_nonempty hne (fun i _ => hcon i)
  have h2 : ∑ i, success P r i ≤ ∑ i : Fin M, (∫ ω, r.π i ω ∂P₀ + ε) :=
    Finset.sum_le_sum (fun i _ => hle i)
  rw [Finset.sum_add_distrib, hsum0] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
  have : (M:ℝ) * (1 / M + ε) = 1 + M * ε := by field_simp
  linarith

/-- Uniform guessing. -/
noncomputable def uniformRule (M : ℕ) (hM : 1 ≤ M) : Rule M Ω where
  π := fun _ _ => 1 / M
  meas := fun _ => measurable_const
  nonneg := fun _ _ => by positivity
  sum_one := fun _ => by
    have : (M:ℝ) ≠ 0 := by have : (1:ℝ) ≤ M := by exact_mod_cast hM
                           linarith
    simp [Finset.card_univ]; field_simp

theorem uniform_success {M : ℕ} (hM : 1 ≤ M) (P : Fin M → Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] (i : Fin M) :
    success P (uniformRule M hM) i = 1 / M := by
  simp [success, uniformRule]

/-- **Part II: identical laws ⇒ minimax success exactly `1/M`, error exactly `1 - 1/M`.**
Every rule has some hypothesis with success ≤ 1/M (error ≥ 1 - 1/M), and uniform guessing
has success exactly 1/M under every hypothesis. -/
theorem minimax_identical {M : ℕ} (hM : 1 ≤ M) (P₀ : Measure Ω) [IsProbabilityMeasure P₀] :
    (∀ r : Rule M Ω, ∃ i, 1 - success (fun _ => P₀) r i ≥ 1 - 1 / M) ∧
    (∀ i, 1 - success (fun _ => P₀) (uniformRule M hM) i = 1 - 1 / M) := by
  constructor
  · intro r
    obtain ⟨i, hi⟩ := exists_success_le hM (fun _ => P₀) P₀ 0
      (fun i h _ _ => by simp) r
    exact ⟨i, by linarith⟩
  · intro i; rw [uniform_success hM]

/-- **Randomized v6 / Noisy note core, limiting form.** If for every `ε > 0` the hypotheses
have transcript laws within `ε` of a common law, then no rule can guarantee worst-case success
above `1/M` uniformly over those laws: for every `c > 1/M` some admissible family and some
hypothesis has success `< c`. For `J` cutoffs take `M = J`; for `K` finite labels plus `∞`
take `M = K + 1` (giving `1/2` when `K = 1`). -/
theorem limit_success_le {M : ℕ} (hM : 1 ≤ M)
    (fam : ℝ → Fin M → Measure Ω) [∀ ε i, IsProbabilityMeasure (fam ε i)]
    (base : ℝ → Measure Ω) [∀ ε, IsProbabilityMeasure (base ε)]
    (hfam : ∀ ε > 0, ∀ i (h : Ω → ℝ), Measurable h → (∀ ω, 0 ≤ h ω ∧ h ω ≤ 1) →
      |∫ ω, h ω ∂(fam ε i) - ∫ ω, h ω ∂(base ε)| ≤ ε)
    (r : Rule M Ω) (c : ℝ) (hc : 1 / (M:ℝ) < c) :
    ∃ ε > 0, ∃ i, success (fam ε) r i < c := by
  refine ⟨(c - 1 / M) / 2, by linarith, ?_⟩
  obtain ⟨i, hi⟩ := exists_success_le hM (fam ((c - 1 / M) / 2)) (base ((c - 1 / M) / 2))
    ((c - 1 / M) / 2) (hfam _ (by linarith)) r
  exact ⟨i, by linarith⟩

end GDT.Minimax

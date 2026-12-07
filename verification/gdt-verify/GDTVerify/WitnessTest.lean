import Mathlib

/-!
# Supplied-witness test (Theorem A upper bound)

Source: EJS (`EJS-Dimension-Recovery.tex.txt`, line 47): "For the given-witness upper bound the
empirical mean of Σ w_i w_j cos(X|x_i-x_j|) has summands in [-1,1] and expectation Q_f.
Thresholding at -δ/2 and applying Hoeffding gives both error bounds." Unified manuscript:
"range [−1, 1] per observation, giving N ≥ 8δ^{-2} log(1/α) by Hoeffding";
"Hoeffding’s inequality bounds each error by exp(−N δ^2/8)."

Formalized: for i.i.d.-style independent scores `Z i ∈ [-1,1]` with common mean `q`,
the test "reject when Σ_{i<N} Z_i < -Nδ/2" has
* type I error ≤ exp(-Nδ²/8) when `q ≥ 0` (null: admissible in the tested dimension),
* type II error ≤ exp(-Nδ²/8) when `q ≤ -δ` (alternative with margin δ),
and `N ≥ 8 δ^{-2} log(1/α)` makes both ≤ α. The facts that the score is bounded by 1 (from
Σ|w_i| ≤ 1) and has mean Q_f are the modelling inputs (hypotheses `hZ`, `hmean`).
-/

namespace GDT.WitnessTest

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma upper_tail (Y : ℕ → Ω → ℝ) (hind : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    (hY : ∀ i ω, Y i ω ∈ Set.Icc (-1:ℝ) 1) (m : ℝ) (hmean : ∀ i, μ[Y i] = m)
    (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i ∈ Finset.range N, (Y i ω - m)} ≤ exp (-t ^ 2 / (2 * N)) := by
  have hsub : ∀ i < N, HasSubgaussianMGF (fun ω => Y i ω - m) 1 μ := by
    intro i _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := Y i) (a := -1) (b := 1)
      (hmeas i).aemeasurable (Filter.Eventually.of_forall (hY i))
    rw [hmean i] at h
    have hc : ((‖(1:ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
      ext; simp; norm_num
    rwa [hc] at h
  have hind' : iIndepFun (fun i ω => Y i ω - m) μ :=
    hind.comp (fun _ x => x - m) (fun _ => measurable_id.sub_const m)
  have := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind' hsub ht
  simpa using this

/-- Type II error: alternative with margin `δ` (`q ≤ -δ`) is accepted with probability at most
`exp(-Nδ²/8)`. -/
theorem type_two (Z : ℕ → Ω → ℝ) (hind : iIndepFun Z μ) (hmeas : ∀ i, Measurable (Z i))
    (hZ : ∀ i ω, Z i ω ∈ Set.Icc (-1:ℝ) 1) (q δ : ℝ) (hδ : 0 ≤ δ) (hmean : ∀ i, μ[Z i] = q)
    (halt : q ≤ -δ) (N : ℕ) :
    μ.real {ω | -(N * δ / 2) ≤ ∑ i ∈ Finset.range N, Z i ω} ≤ exp (-(N * δ ^ 2) / 8) := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  calc μ.real {ω | -(N * δ / 2) ≤ ∑ i ∈ Finset.range N, Z i ω}
      ≤ μ.real {ω | N * δ / 2 ≤ ∑ i ∈ Finset.range N, (Z i ω - q)} := by
        apply measureReal_mono _ (measure_ne_top _ _)
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        nlinarith
    _ ≤ exp (-(N * δ / 2) ^ 2 / (2 * N)) :=
        upper_tail Z hind hmeas hZ q hmean N _ (by positivity)
    _ = exp (-(N * δ ^ 2) / 8) := by
        congr 1; field_simp; ring

/-- Type I error: an admissible null (`q ≥ 0`) is rejected with probability at most
`exp(-Nδ²/8)`. -/
theorem type_one (Z : ℕ → Ω → ℝ) (hind : iIndepFun Z μ) (hmeas : ∀ i, Measurable (Z i))
    (hZ : ∀ i ω, Z i ω ∈ Set.Icc (-1:ℝ) 1) (q δ : ℝ) (hδ : 0 ≤ δ) (hmean : ∀ i, μ[Z i] = q)
    (hnull : 0 ≤ q) (N : ℕ) :
    μ.real {ω | ∑ i ∈ Finset.range N, Z i ω < -(N * δ / 2)} ≤ exp (-(N * δ ^ 2) / 8) := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  let Y : ℕ → Ω → ℝ := fun i ω => -Z i ω
  have hindY : iIndepFun Y μ := hind.comp (fun _ x => -x) (fun _ => measurable_neg)
  have hY : ∀ i ω, Y i ω ∈ Set.Icc (-1:ℝ) 1 := by
    intro i ω; obtain ⟨h1, h2⟩ := hZ i ω; exact ⟨by simp [Y]; linarith, by simp [Y]; linarith⟩
  have hmeanY : ∀ i, μ[Y i] = -q := by intro i; simp [Y, integral_neg, hmean i]
  calc μ.real {ω | ∑ i ∈ Finset.range N, Z i ω < -(N * δ / 2)}
      ≤ μ.real {ω | N * δ / 2 ≤ ∑ i ∈ Finset.range N, (Y i ω - -q)} := by
        apply measureReal_mono _ (measure_ne_top _ _)
        intro ω hω
        simp only [Set.mem_ofPred_eq, Y] at hω ⊢
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        nlinarith
    _ ≤ exp (-(N * δ / 2) ^ 2 / (2 * N)) :=
        upper_tail Y hindY (fun i => (hmeas i).neg) hY (-q) hmeanY N _ (by positivity)
    _ = exp (-(N * δ ^ 2) / 8) := by
        congr 1; field_simp; ring

/-- Sample size: `N ≥ 8 δ^{-2} log(1/α)` gives `exp(-Nδ²/8) ≤ α`. -/
theorem sample_size (N δ α : ℝ) (hδ : 0 < δ) (hα : 0 < α)
    (hN : 8 / δ ^ 2 * Real.log (1 / α) ≤ N) : exp (-(N * δ ^ 2) / 8) ≤ α := by
  have h1 : Real.log (1 / α) ≤ N * δ ^ 2 / 8 := by
    have := mul_le_mul_of_nonneg_right hN (by positivity : (0:ℝ) ≤ δ ^ 2 / 8)
    have e : 8 / δ ^ 2 * Real.log (1 / α) * (δ ^ 2 / 8) = Real.log (1 / α) := by
      field_simp
    linarith
  rw [one_div, Real.log_inv] at h1
  calc exp (-(N * δ ^ 2) / 8) ≤ exp (Real.log α) := by
      e N, (Y exp_le_exp.mpr; linarith
    _ = α := exp_log hα

end GDT.WitnessTest

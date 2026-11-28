import HeatChecks
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open MeasureTheory Finset
noncomputable section
namespace HeatChecks
/-- Real finite-Gram form of the sufficiency direction of Bochner's criterion.
Phases can in particular be inner products with arbitrary frequency vectors. -/
theorem cosine_spectral_gram {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {ι : Type*} [Fintype ι]
    (phase : ι → Ω → ℝ) (hm : ∀ i, Measurable (phase i)) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, (c i*c j) *
      ∫ w, Real.cos (phase i w - phase j w) ∂μ := by
  let term := fun i j w => (c i*c j) * Real.cos (phase i w-phase j w)
  have hi (i j) : Integrable (term i j) μ := by
    apply Integrable.const_mul
    apply (integrable_const (μ := μ) (1:ℝ)).mono'
      ((Real.continuous_cos.measurable.comp ((hm i).sub (hm j))).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun w => by
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (phase i w-phase j w)
  have hg (w) : ∑ i, ∑ j, term i j w =
      (∑ i, c i*Real.cos (phase i w))^2 + (∑ i, c i*Real.sin (phase i w))^2 := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [term, Real.cos_sub]
    ring
  have nonneg := integral_nonneg (μ := μ) (f := fun w => ∑ i, ∑ j, term i j w)
    (fun w => by change 0 ≤ ∑ i, ∑ j, term i j w; rw [hg]; positivity)
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))] at nonneg
  simpa only [integral_finset_sum _ (fun j _ => hi _ j), term, integral_const_mul] using nonneg

end HeatChecks
#print axioms HeatChecks.cosine_spectral_gram

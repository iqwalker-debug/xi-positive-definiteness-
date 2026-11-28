import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

open MeasureTheory BoundedContinuousFunction Filter
open scoped ENNReal
noncomputable section
namespace HeatChecks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Signed angular-frequency Fourier transform with the positive exponential convention. -/
def signedTransform (m : Measure E) (f : E → ℝ) (t : E) : ℂ :=
  ∫ x, f x • innerProbChar t x ∂m

private def positivePartMeasure (m : Measure E) (f : E → ℝ) : Measure E :=
  m.withDensity fun x => ENNReal.ofReal (f x)

private theorem char_pos (m : Measure E) (f : E → ℝ) (hf : Continuous f) (t : E) :
    charFun (positivePartMeasure m f) t =
      ∫ x, max (f x) 0 • innerProbChar t x ∂m := by
  rw [charFun_eq_integral_innerProbChar, positivePartMeasure,
    integral_withDensity_eq_integral_toReal_smul (hf.measurable.ennreal_ofReal)
       (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal']

private theorem int_pos (m : Measure E) (f : E → ℝ) (hf : Continuous f) (hi : Integrable f m)
    (t : E) : Integrable (fun x => max (f x) 0 • innerProbChar t x) m := by
  haveI : IsFiniteMeasure (positivePartMeasure m f) := isFiniteMeasure_withDensity_ofReal hi.2
  have h := (innerProbChar t).integrable (μ := positivePartMeasure m f)
  have hh := (integrable_withDensity_iff_integrable_smul' hf.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).1 h
  simpa only [ENNReal.toReal_ofReal'] using hh

private theorem signed_split (m : Measure E) (f : E → ℝ) (hf : Continuous f)
    (hi : Integrable f m) (t : E) :
    signedTransform m f t = charFun (positivePartMeasure m f) t -
      charFun (positivePartMeasure m (fun x => -f x)) t := by
  rw [char_pos m f hf, char_pos m _ hf.neg, ← integral_sub (int_pos m f hf hi t)
    (int_pos m _ hf.neg hi.neg t)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← sub_smul]
  by_cases hx : 0 ≤ f x
  · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
  · simp [max_eq_right (le_of_not_ge hx), max_eq_left (neg_nonneg.mpr (le_of_not_ge hx))]

/-- With full support, a continuous integrable signed density has a positive
spectral representative exactly when it is nonnegative at every point. -/
theorem positive_rep_iff [SecondCountableTopology E] [CompleteSpace E] (m : Measure E) [m.IsOpenPosMeasure] (f : E → ℝ)
    (hf : Continuous f) (hi : Integrable f m) :
    (∃ μ : Measure E, IsFiniteMeasure μ ∧ charFun μ = signedTransform m f) ↔ ∀ x, 0 ≤ f x := by
  let P := positivePartMeasure m f
  let N := positivePartMeasure m (fun x => -f x)
  haveI : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hi.2
  haveI : IsFiniteMeasure N := isFiniteMeasure_withDensity_ofReal hi.neg.2
  constructor
  · rintro ⟨μ,hμ,h⟩
    letI := hμ
    have heq : μ + N = P := by
      apply Measure.ext_of_charFun
      funext t
      rw [charFun_eq_integral_innerProbChar, integral_add_measure
        ((innerProbChar t).integrable (μ := μ)) ((innerProbChar t).integrable (μ := N)),
        ← charFun_eq_integral_innerProbChar, ← charFun_eq_integral_innerProbChar,
        h, signed_split m f hf hi, sub_add_cancel]
    have hle : N ≤ P := by
      rw [← heq]
      intro s
      simp [Measure.add_apply]
    have hs : P ⟂ₘ N := withDensity_ofReal_mutuallySingular hf.measurable
    have hz : N = 0 := (Measure.MutuallySingular.self_iff N).1 (hs.mono hle le_rfl)
    have hae := (withDensity_eq_zero_iff (μ := m) hf.neg.measurable.ennreal_ofReal.aemeasurable).1 hz
    have all := Measure.eq_of_ae_eq hae (ENNReal.continuous_ofReal.comp hf.neg) continuous_const
    intro x
    have hx : ENNReal.ofReal (-f x) = 0 := congrFun all x
    exact neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hx)
  · intro hn
    refine ⟨P, inferInstance, funext fun t => ?_⟩
    rw [show P = positivePartMeasure m f from rfl, char_pos m f hf]
    simp only [signedTransform, max_eq_left (hn _)]

end HeatChecks
#print axioms HeatChecks.positive_rep_iff

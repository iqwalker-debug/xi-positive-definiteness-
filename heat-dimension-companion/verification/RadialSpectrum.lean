import SpectralSign
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open MeasureTheory BoundedContinuousFunction
noncomputable section
namespace HeatChecks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The Fourier transform of a radial signed density is constant on spheres. -/
theorem radial_transform_eq (p : ℝ → ℝ) {v w : E} (hw : ‖v‖ = ‖w‖) :
    signedTransform volume (fun x : E => p ‖x‖) v =
    signedTransform volume (fun x : E => p ‖x‖) w := by
  let U := (ℝ ∙ (v-w))ᗮ.reflection
  have hU : U v = w := Submodule.reflection_sub hw
  unfold signedTransform
  rw [← U.measurePreserving.integral_comp U.toMeasurableEquiv.measurableEmbedding
    (fun x : E => p ‖x‖ • innerProbChar w x)]
  apply integral_congr_ae
  filter_upwards with x
  simp [← hU, innerProbChar_apply, U.inner_map_map]

/-- A single-axis Fourier calculation for an integrable radial density
decides positive spectral representability of the entire radial profile. -/
theorem radial_rep_iff (e : E) (he : ‖e‖ = 1) (p : ℝ → ℝ) (F : ℝ → ℂ)
    (hp : Continuous p) (hi : Integrable (fun x : E => p ‖x‖))
    (axis : ∀ s ≥ (0:ℝ), signedTransform volume (fun x : E => p ‖x‖) (s • e) = F s) :
    (∃ μ : Measure E, IsFiniteMeasure μ ∧ charFun μ = fun t => F ‖t‖) ↔
    ∀ r ≥ (0:ℝ), 0 ≤ p r := by
  have transform : signedTransform volume (fun x : E => p ‖x‖) = fun t => F ‖t‖ := by
    funext t
    rw [← axis _ (norm_nonneg t)]
    exact radial_transform_eq p (by simp [norm_smul,he])
  rw [← transform, positive_rep_iff volume (fun x : E => p ‖x‖) (hp.comp continuous_norm) hi]
  constructor
  · intro hn r hr
    simpa [norm_smul, he, abs_of_nonneg hr] using hn (r • e)
  · exact fun hn x => hn _ (norm_nonneg x)

end HeatChecks
#print axioms HeatChecks.radial_transform_eq
#print axioms HeatChecks.radial_rep_iff

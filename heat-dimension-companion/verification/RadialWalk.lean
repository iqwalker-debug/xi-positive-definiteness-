import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace HeatChecks

/-- Integrating out a two-dimensional plane in squared-radius coordinates.
The factor 1/pi is for angular frequencies. -/
theorem radial_two_plane (p dp : ℝ → ℝ) (s : ℝ)
    (hd : ∀ x ≥ s, HasDerivAt p (dp x) x)
    (hdec : Tendsto p atTop (𝓝 0))
    (hint : IntegrableOn (fun r : ℝ => 2*r*dp (s+r^2)) (Ioi 0)) :
    (∫ u : ℝ × ℝ, -dp (s+(u.1^2+u.2^2))/Real.pi) = p s := by
  have hc (r : ℝ) : HasDerivAt (fun t : ℝ => p (s+t^2)) (2*r*dp (s+r^2)) r := by
    have hh := (hd (s+r^2) (by linarith [sq_nonneg r])).comp r
      (((hasDerivAt_id r).pow 2).const_add s)
    convert hh using 1
    simp
    ring
  have htop : Tendsto (fun r : ℝ => s+r^2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hft := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ))
      (fun r _ => hc r) hint (hdec.comp htop)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_sub] at hft
  rw [← integral_comp_polarCoord_symm]
  have eqfun (u : ℝ × ℝ) :
      u.1 • (-dp (s+((polarCoord.symm u).1^2+(polarCoord.symm u).2^2))/π) =
        ((-1/(2*π))*(2*u.1*dp (s+u.1^2))) * (fun _ : ℝ => (1:ℝ)) u.2 := by
    simp only [polarCoord_symm_apply,smul_eq_mul,mul_one]
    have hh := Real.sin_sq_add_cos_sq u.2
    rw [show (u.1*cos u.2)^2+(u.1*sin u.2)^2 = u.1^2 by
      rw [mul_pow,mul_pow,← mul_add,add_comm (cos u.2 ^ 2),hh,mul_one]]
    ring
  simp_rw [eqfun]
  rw [polarCoord_target, Measure.volume_eq_prod, setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun r : ℝ => (-1/(2*π))*(2*r*dp (s+r^2))) (fun _ : ℝ => (1:ℝ))]
  rw [integral_const_mul, hft, setIntegral_const,Real.volume_real_Ioo_of_le (by linarith [pi_pos])]
  simp only [smul_eq_mul,mul_one]
  field_simp
  ring

end HeatChecks
#print axioms HeatChecks.radial_two_plane

import Mathlib
namespace PaperIX
-- Algebraic core only, not a formal Fourier theorem.
theorem q2_threshold (c : ℝ) (hc : 0 ≤ c) :
    (∀ z : ℝ, 0 < z → 0 ≤ (c+z)^2-z) ↔ 1/4 ≤ c := by
  constructor
  · intro h
    have h1 := h (1/4) (by norm_num)
    by_contra hn
    have hh : c < 1/4 := lt_of_not_ge hn
    have hp : 0 < (1/4-c)*(c+3/4) := mul_pos (by linarith) (by linarith)
    nlinarith [h1, hp]
  · intro h z hz
    have hp : 0 ≤ (c-1/4)*(c+1/4+2*z) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (z-1/4), hp]
theorem q3_identity (c z : ℝ) :
  (c+z)*((c+z)^2-z)-z*(2*(c+z)-1) = (c+z)^3-3*(c+z)*z+z := by ring
theorem moment_two (a b c : ℝ) (h : ∀ x y : ℝ, 0 ≤ a*x^2+2*b*x*y+c*y^2) (ha : 0 < a) : 0 ≤ a*c-b^2 := by
  have hh := h (-b) a
  have he : a*(-b)^2+2*b*(-b)*a+c*a^2 = a*(a*c-b^2) := by ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh ha
#print axioms q2_threshold
#print axioms q3_identity
#print axioms moment_two

-- Scaled second Laguerre polynomial: exact cutoff, algebraic core.
theorem laguerre2_scaled (D d : ℝ) (hd : 0 < d) :
    (∀ x : ℝ, 0 ≤ x → 0 ≤ (D-d)+2*(x-(d/2+1))^2) ↔ d ≤ D := by
  constructor
  · intro h
    have hh := h (d/2+1) (by linarith)
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, sub_nonneg] using hh
  · intro h x hx
    have hh : 0 ≤ D-d := sub_nonneg.mpr h
    positivity
#print axioms laguerre2_scaled


-- Pure algebraic sign bridge for a bounded scaled perturbation.
theorem perturbation_sign (u : ℝ) (h : |u| ≤ 1/2) : 0 < 1+u := by
  have hh := (abs_le.mp h).1
  linarith
theorem perturbation_curvature (u v w : ℝ) (hu : |u| ≤ 1/4)
    (hw : w ≤ 3/20) : -2+w/(1+u)-(v/(1+u))^2 ≤ -9/5 := by
  have h1 : 3/4 ≤ 1+u := by linarith [(abs_le.mp hu).1]
  have h2 : 0 < 1+u := by linarith
  have h3 : w/(1+u) ≤ 1/5 := (div_le_iff₀ h2).2 (by linarith)
  nlinarith [sq_nonneg (v/(1+u))]
theorem explicit_next_origin_d3 : (1:ℚ)+(1/12)*(-24) = -1 := by norm_num
theorem explicit_next_origin_d4 : (1:ℚ)+(1/20)*(-315/8) = -31/32 := by norm_num
#print axioms perturbation_sign
#print axioms perturbation_curvature
#print axioms explicit_next_origin_d3
#print axioms explicit_next_origin_d4


-- Algebraic bounds used by the moving-tail approximation theorem.
-- The analytic derivative and convolution bridges are separate obligations.
theorem curvature_uniform (u v w eps B : ℝ) (he : 0 ≤ eps)
    (he1 : eps < 1) (hB : 0 ≤ B) (hu : |u| ≤ eps) (hw : w ≤ B) :
    -2+w/(1+u)-(v/(1+u))^2 ≤ -2+B/(1-eps) := by
  have h1 : 0 < 1-eps := by linarith
  have h2 : 1-eps ≤ 1+u := by linarith [(abs_le.mp hu).1]
  have h3 : 0 < 1+u := lt_of_lt_of_le h1 h2
  have h4 : w/(1+u) ≤ B/(1+u) := (div_le_div_iff₀ h3 h3).2
    (mul_le_mul_of_nonneg_right hw (le_of_lt h3))
  have h5 : B/(1+u) ≤ B/(1-eps) := (div_le_div_iff₀ h3 h1).2
    (mul_le_mul_of_nonneg_left h2 hB)
  nlinarith [sq_nonneg (v/(1+u)), le_trans h4 h5]
theorem smoothing_rescale_curvature (eta tau : ℝ) (he : 0 ≤ eta)
    (he2 : eta ≤ 2) (ht : 0 ≤ tau) :
    eta ≤ (1+2*tau)*eta/(1+eta*tau) := by
  have h1 : 0 < 1+eta*tau := by positivity
  apply (le_div_iff₀ h1).2
  have hh : 0 ≤ eta*tau*(2-eta) :=
    mul_nonneg (mul_nonneg he ht) (sub_nonneg.mpr he2)
  nlinarith [hh]
#print axioms curvature_uniform
#print axioms smoothing_rescale_curvature


-- Telescoping potential for the multiscale sharpness construction.
noncomputable def dyadicPotential (s : ℝ) : ℝ :=
  if s ≤ 1 then 2*s else 4-2/s
theorem dyadicPotential_bounds (s : ℝ) (hs : 0 < s) :
    0 ≤ dyadicPotential s ∧ dyadicPotential s ≤ 4 := by
  unfold dyadicPotential
  split_ifs with h
  · constructor <;> linarith
  · have hs1 : 1 < s := lt_of_not_ge h
    have h0 : 0 ≤ 2/s := by positivity
    have h2 : 2/s ≤ 2 := (div_le_iff₀ hs).2 (by linarith)
    constructor <;> linarith
theorem dyadicPotential_step (s : ℝ) (hs : 0 < s) :
    min s (1/s) ≤ dyadicPotential (2*s) - dyadicPotential s := by
  unfold dyadicPotential
  by_cases h : s ≤ 1
  · rw [if_pos h]
    by_cases h' : 2*s ≤ 1
    · rw [if_pos h']
      linarith [min_le_left s (1/s)]
    · rw [if_neg h']
      have hh : 0 ≤ (1-s)*(3*s-1) :=
        mul_nonneg (by linarith) (by linarith)
      have hdiv : 1/s ≤ 4-3*s := (div_le_iff₀ hs).2 (by nlinarith [hh])
      have heq : (2:ℝ)/(2*s) = 1/s := by ring
      rw [heq]
      linarith [min_le_left s (1/s)]
  · have h' : ¬ 2*s ≤ 1 := by linarith [lt_of_not_ge h]
    rw [if_neg h, if_neg h']
    have heq : (2:ℝ)/(2*s) = 1/s := by ring
    rw [heq]
    calc
      min s (1/s) ≤ 1/s := min_le_right _ _
      _ = 4 - 1/s - (4 - 2/s) := by ring
theorem dyadic_sum_telescope (s : ℝ) (hs : 0 < s) (N : ℕ) :
    (∑ i ∈ Finset.range N, min ((2:ℝ)^i*s) (1/((2:ℝ)^i*s))) ≤
      dyadicPotential ((2:ℝ)^N*s) - dyadicPotential s := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hp : 0 < (2:ℝ)^n*s := by positivity
    have hh := dyadicPotential_step ((2:ℝ)^n*s) hp
    have he : (2:ℝ)^(n+1)*s = 2*((2:ℝ)^n*s) := by rw [pow_succ]; ring
    rw [he]
    linarith
theorem dyadic_sum_bound (s : ℝ) (hs : 0 < s) (N : ℕ) :
    (∑ i ∈ Finset.range N, min ((2:ℝ)^i*s) (1/((2:ℝ)^i*s))) ≤ 4 := by
  have h := dyadic_sum_telescope s hs N
  have h0 := (dyadicPotential_bounds s hs).1
  have hp : 0 < (2:ℝ)^N*s := by positivity
  have h4 := (dyadicPotential_bounds ((2:ℝ)^N*s) hp).2
  linarith
#print axioms dyadicPotential_bounds
#print axioms dyadicPotential_step
#print axioms dyadic_sum_telescope
#print axioms dyadic_sum_bound


section MarginalInversion
open MeasureTheory Set Filter
open scoped Topology

-- Actual improper integral, not an abstract axiom for inversion.
theorem improper_signed_derivative (f fp : ℝ → ℝ) (a : ℝ)
    (hc : ContinuousWithinAt f (Ici a) a)
    (hd : ∀ x ∈ Ioi a, HasDerivAt f (fp x) x)
    (hi : IntegrableOn fp (Ioi a))
    (hl : Tendsto f atTop (𝓝 0)) :
    (∫ x in Ioi a, -fp x) = f a := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi hl
  rw [integral_neg, h]
  ring

-- Integer right-sided iterated primitive; analytic hypotheses are explicit.
noncomputable def rightPrimitive (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ x in Ioi a, f x

theorem rightPrimitive_signed_derivative (f fp : ℝ → ℝ)
    (hc : Continuous f)
    (hd : ∀ x : ℝ, HasDerivAt f (fp x) x)
    (hi : ∀ a : ℝ, IntegrableOn fp (Ioi a))
    (hl : Tendsto f atTop (𝓝 0)) :
    rightPrimitive (fun x => -fp x) = f := by
  funext a
  exact improper_signed_derivative f fp a hc.continuousAt.continuousWithinAt
    (fun x _ => hd x) (hi a) hl

-- Finite chain of signed derivatives. Each link uses the actual integral above.
theorem iterated_rightPrimitive (q : ℕ → ℝ → ℝ)
    (h : ∀ n, rightPrimitive (q (n+1)) = q n) (m : ℕ) :
    (rightPrimitive^[m]) (q m) = q 0 := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, h n]
    exact ih

#print axioms improper_signed_derivative
#print axioms rightPrimitive_signed_derivative
#print axioms iterated_rightPrimitive
end MarginalInversion


section HalfOrderBridge
open MeasureTheory Set

-- Actual Abel operator, defined by the half-order kernel.
noncomputable def rightAbel (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ u in Ioi (0 : ℝ), f (x+u) / Real.sqrt u) / Real.sqrt Real.pi

theorem rightAbel_nonneg (f : ℝ → ℝ) (x : ℝ)
    (h : ∀ u > 0, 0 ≤ f (x+u)) : 0 ≤ rightAbel f x := by
  unfold rightAbel
  apply div_nonneg
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact div_nonneg (h u hu) (Real.sqrt_nonneg u)
  · exact Real.sqrt_nonneg _

-- Conditional assembly: the analytic identity rightAbel ∘ rightAbel =
-- rightPrimitive is deliberately an explicit hypothesis, not a proved lemma.
theorem halfOrder_inversion_conditional (q : ℕ → ℝ → ℝ)
    (hchain : ∀ n, rightPrimitive (q (n+1)) = q n)
    (m : ℕ)
    (hsquare : rightAbel (rightAbel (q (m+1))) = rightPrimitive (q (m+1))) :
    (rightPrimitive^[m]) (rightAbel (rightAbel (q (m+1)))) = q 0 := by
  rw [hsquare, hchain m]
  exact iterated_rightPrimitive q hchain m

#print axioms rightAbel_nonneg
#print axioms halfOrder_inversion_conditional
end HalfOrderBridge


section AbelPolar
open MeasureTheory Set

-- Full-plane radial change of variables, using Mathlib's actual Jacobian theorem.
theorem radial_polar_integral (f : ℝ → ℝ) (x : ℝ) :
    (∫ p : ℝ × ℝ, f (x + p.1^2 + p.2^2)) =
    ∫ p in polarCoord.target, p.1 * f (x + p.1^2) := by
  rw [← integral_comp_polarCoord_symm (fun p : ℝ × ℝ => f (x + p.1^2 + p.2^2))]
  apply integral_congr_ae
  filter_upwards [] with p
  rw [polarCoord_symm_apply]
  simp only [smul_eq_mul]
  have h : x + (p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2 =
      x + p.1^2 := by
    calc
      _ = x + p.1^2 * (Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [h]

-- Square substitution: removes the singular half-order kernel.
theorem abel_square_substitution (f : ℝ → ℝ) (x : ℝ) :
    (∫ u in Ioi (0 : ℝ), f (x+u) / Real.sqrt u) =
    ∫ r in Ioi (0 : ℝ), 2 * f (x+r^2) := by
  rw [← integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ => f (x+u) / Real.sqrt u) (p := (2:ℝ)) (by norm_num)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hrp : 0 < r := hr
  simp only [Real.rpow_two, show (2:ℝ)-1=1 by norm_num, Real.rpow_one,
    smul_eq_mul, Real.sqrt_sq_eq_abs, abs_of_pos hrp]
  field_simp

#print axioms radial_polar_integral
#print axioms abel_square_substitution
end AbelPolar


section AbelAssembly
open MeasureTheory Set

-- Fubini for the genuine two-dimensional radial integrand.
theorem radial_fubini (f : ℝ → ℝ) (x : ℝ)
    (hi : Integrable (fun p : ℝ × ℝ => f (x+p.1^2+p.2^2))) :
    (∫ p : ℝ × ℝ, f (x+p.1^2+p.2^2)) =
      ∫ r : ℝ, ∫ s : ℝ, f (x+r^2+s^2) := by
  exact integral_prod _ hi

theorem rightAbel_quadrature (f : ℝ → ℝ) (x : ℝ) :
    rightAbel f x = (2 / Real.sqrt Real.pi) *
      (∫ r in Ioi (0:ℝ), f (x+r^2)) := by
  unfold rightAbel
  rw [abel_square_substitution, integral_const_mul]
  ring

-- Isolate the actual remaining geometric integral reduction.
-- The hypothesis hquad is NOT discharged by this declaration.
theorem rightAbel_square_of_quadrant (f : ℝ → ℝ) (x : ℝ)
    (hquad : (∫ r in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ),
       f (x+r^2+s^2)) = Real.pi / 4 * rightPrimitive f x) :
    rightAbel (rightAbel f) x = rightPrimitive f x := by
  rw [rightAbel_quadrature]
  have h : (fun r : ℝ => rightAbel f (x+r^2)) =
      fun r : ℝ => (2 / Real.sqrt Real.pi) *
        (∫ s in Ioi (0:ℝ), f (x+r^2+s^2)) := by
    funext r
    exact rightAbel_quadrature f (x+r^2)
  rw [h, integral_const_mul, hquad]
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  field_simp
  rw [hsq]
  <;> ring
#print axioms radial_fubini
#print axioms rightAbel_quadrature
#print axioms rightAbel_square_of_quadrant
end AbelAssembly


section QuadrantBridge
open MeasureTheory Set

-- Reflection of even radial integrands, using the actual Lebesgue integral.
theorem even_integral_twice (h : ℝ → ℝ) (he : ∀ r, h |r| = h r) :
    (∫ r : ℝ, h r) = 2 * ∫ r in Ioi (0:ℝ), h r := by
  have hh : (fun r : ℝ => h |r|) = h := funext he
  have h' := integral_comp_abs (f := h)
  rw [hh] at h'
  exact h'

theorem radial_four_quadrants (f : ℝ → ℝ) (x : ℝ)
    (hi : Integrable (fun p : ℝ × ℝ => f (x+p.1^2+p.2^2))) :
    (∫ p : ℝ × ℝ, f (x+p.1^2+p.2^2)) =
       4 * (∫ r in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), f (x+r^2+s^2)) := by
  rw [radial_fubini f x hi]
  have ho : ∀ r : ℝ, (∫ s : ℝ, f (x+|r|^2+s^2)) =
      ∫ s : ℝ, f (x+r^2+s^2) := by
    intro r
    rw [sq_abs]
  rw [even_integral_twice _ ho]
  have hin : (fun r : ℝ => ∫ s : ℝ, f (x+r^2+s^2)) =
      fun r : ℝ => 2 * (∫ s in Ioi (0:ℝ), f (x+r^2+s^2)) := by
    funext r
    apply even_integral_twice
    intro s
    rw [sq_abs]
  rw [hin, integral_const_mul]
  ring

theorem radial_square_weight (f : ℝ → ℝ) (x : ℝ) :
    (∫ r in Ioi (0:ℝ), r * f (x+r^2)) =
      (1/2 : ℝ) * (∫ u in Ioi (0:ℝ), f (x+u)) := by
  have h := integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ => f (x+u)) (p := (2:ℝ)) (by norm_num)
  simp only [Real.rpow_two, show (2:ℝ)-1=1 by norm_num,
    Real.rpow_one, smul_eq_mul] at h
  have he : (fun r : ℝ => 2*r*f (x+r^2)) =
      fun r : ℝ => 2*(r*f (x+r^2)) := by
    funext r
    ring
  rw [he, integral_const_mul] at h
  linarith

-- Integrability of the transformed integrand is stated, not silently assumed.
theorem radial_polar_reduce (f : ℝ → ℝ) (x : ℝ)
    (hi : Integrable (fun p : ℝ × ℝ => p.1*f (x+p.1^2))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi)))) :
    (∫ p : ℝ × ℝ, f (x+p.1^2+p.2^2)) =
      Real.pi * (∫ u in Ioi (0:ℝ), f (x+u)) := by
  rw [radial_polar_integral, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, integral_prod _ hi]
  have key : ∀ r : ℝ, (∫ _t in Ioo (-Real.pi) Real.pi, r*f (x+r^2)) =
      (2*Real.pi)*(r*f (x+r^2)) := by
    intro r
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),
      smul_eq_mul]
    ring
  simp only [key]
  rw [integral_const_mul, radial_square_weight]
  ring

#print axioms even_integral_twice
#print axioms radial_four_quadrants
#print axioms radial_square_weight
#print axioms radial_polar_reduce
end QuadrantBridge


section AbelComposition
open MeasureTheory Set

-- Translation of the ordinary right-sided primitive.
theorem rightPrimitive_translate (f : ℝ → ℝ) (x : ℝ) :
    (∫ u in Ioi (0:ℝ), f (x+u)) = rightPrimitive f x := by
  unfold rightPrimitive
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self (fun v => (Ioi x).indicator f v) x]
  congr 1
  funext u
  by_cases h : 0 < u
  · simp [Set.indicator, h]
  · simp [Set.indicator, h]

-- No assumed quadrant identity: derive it from the preceding analytic lemmas.
theorem radial_quadrant_identity (f : ℝ → ℝ) (x : ℝ)
    (hi : Integrable (fun p : ℝ × ℝ => f (x+p.1^2+p.2^2)))
    (hp : Integrable (fun p : ℝ × ℝ => p.1*f (x+p.1^2))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi)))) :
    (∫ r in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), f (x+r^2+s^2)) =
      Real.pi / 4 * rightPrimitive f x := by
  have h1 := radial_four_quadrants f x hi
  have h2 := radial_polar_reduce f x hp
  rw [rightPrimitive_translate] at h2
  linarith

theorem rightAbel_square (f : ℝ → ℝ) (x : ℝ)
    (hi : Integrable (fun p : ℝ × ℝ => f (x+p.1^2+p.2^2)))
    (hp : Integrable (fun p : ℝ × ℝ => p.1*f (x+p.1^2))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi)))) :
    rightAbel (rightAbel f) x = rightPrimitive f x :=
  rightAbel_square_of_quadrant f x (radial_quadrant_identity f x hi hp)

#print axioms rightPrimitive_translate
#print axioms radial_quadrant_identity
#print axioms rightAbel_square
end AbelComposition


section AbelIntegrability
open MeasureTheory Set

-- The one-dimensional weighted radial integral is integrable by substitution,
-- rather than assumed independently of the translated profile.
theorem radial_weight_integrable (f : ℝ → ℝ) (x : ℝ)
    (h : IntegrableOn (fun u : ℝ => f (x+u)) (Ioi (0:ℝ))) :
    IntegrableOn (fun r : ℝ => r * f (x+r^2)) (Ioi (0:ℝ)) := by
  have hh := (integrableOn_Ioi_comp_rpow_iff'
    (fun u : ℝ => f (x+u)) (p := (2:ℝ)) (by norm_num)).2 h
  simpa only [show (2:ℝ)-1=1 by norm_num, Real.rpow_one,
    Real.rpow_two, smul_eq_mul] using hh

theorem polar_weight_integrable (f : ℝ → ℝ) (x : ℝ)
    (h : IntegrableOn (fun u : ℝ => f (x+u)) (Ioi (0:ℝ))) :
    Integrable (fun p : ℝ × ℝ => p.1*f (x+p.1^2))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
  have hr := radial_weight_integrable f x h
  have ht : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo (-Real.pi) Real.pi) := by
    refine integrableOn_const ?_ ?_
    · rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    · exact enorm_ne_top
  simpa only [mul_one] using hr.integrable.mul_prod ht.integrable

-- A finite absolute tail integral suffices for the Cartesian integral.
-- Use the polar identity for the nonnegative extended integral, so that
-- the zero convention for nonintegrable Bochner integrals cannot hide a gap.
theorem cartesian_radial_integrable (f : ℝ → ℝ) (x : ℝ)
    (hc : Continuous f)
    (h : IntegrableOn (fun u : ℝ => f (x+u)) (Ioi (0:ℝ))) :
    Integrable (fun p : ℝ × ℝ => f (x+p.1^2+p.2^2)) := by
  have hp := polar_weight_integrable f x h
  have hp' : IntegrableOn (fun p : ℝ × ℝ => p.1*f (x+p.1^2)) polarCoord.target := by
    rw [IntegrableOn, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hp
  have hc' : Continuous (fun p : ℝ × ℝ => f (x+p.1^2+p.2^2)) := by
    fun_prop
  refine ⟨hc'.aestronglyMeasurable, ?_⟩
  change (∫⁻ p : ℝ × ℝ, ‖f (x+p.1^2+p.2^2)‖ₑ) < ⊤
  rw [← lintegral_comp_polarCoord_symm
    (fun p : ℝ × ℝ => ‖f (x+p.1^2+p.2^2)‖ₑ)]
  have hh : (∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • ‖f (x+(polarCoord.symm p).1^2+(polarCoord.symm p).2^2)‖ₑ) =
      ∫⁻ p in polarCoord.target, ‖p.1*f (x+p.1^2)‖ₑ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (by rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    have hr : 0 < p.1 := by
      rw [polarCoord_target] at hp
      exact hp.1
    rw [polarCoord_symm_apply]
    have he : x + (p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2 =
        x + p.1^2 := by
      calc
        _ = x + p.1^2*(Real.sin p.2^2+Real.cos p.2^2) := by ring
        _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
    rw [he, enorm_mul, Real.enorm_of_nonneg hr.le]
    rfl
  rw [hh]
  exact hp'.2

theorem rightAbel_square_of_tail (f : ℝ → ℝ) (x : ℝ)
    (hc : Continuous f)
    (h : IntegrableOn (fun u : ℝ => f (x+u)) (Ioi (0:ℝ))) :
    rightAbel (rightAbel f) x = rightPrimitive f x :=
  rightAbel_square f x (cartesian_radial_integrable f x hc h)
    (polar_weight_integrable f x h)

#print axioms radial_weight_integrable
#print axioms polar_weight_integrable
#print axioms cartesian_radial_integrable
#print axioms rightAbel_square_of_tail
end AbelIntegrability


section HalfOrderTailInversion
open MeasureTheory Set

-- Discharge the square-identity premise using the verified tail theorem.
-- The primitive chain, continuity and tail integrability remain explicit.
theorem halfOrder_inversion_of_tail (q : ℕ → ℝ → ℝ)
    (hchain : ∀ n, rightPrimitive (q (n+1)) = q n)
    (m : ℕ)
    (hc : Continuous (q (m+1)))
    (htail : ∀ x : ℝ, IntegrableOn (fun u : ℝ => q (m+1) (x+u)) (Ioi (0:ℝ))) :
    (rightPrimitive^[m]) (rightAbel (rightAbel (q (m+1)))) = q 0 := by
  apply halfOrder_inversion_conditional q hchain m
  funext x
  exact rightAbel_square_of_tail (q (m+1)) x hc (htail x)

#print axioms halfOrder_inversion_of_tail
end HalfOrderTailInversion


section SchwartzTail
open MeasureTheory Set
open scoped SchwartzMap

-- For a Schwartz profile on the real line, its translated tail is integrable.
-- This does not assert that x ↦ f (sqrt x) is Schwartz on the full line.
theorem schwartz_translated_tail (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    IntegrableOn (fun u : ℝ => f (x+u)) (Ioi (0:ℝ)) := by
  have hf : Integrable (fun u : ℝ => f u) := f.integrable
  have ht : Integrable (fun u : ℝ => f (x+u)) := by
    first
    | exact hf.comp_add_left x
    | simpa only [add_comm] using hf.comp_add_right x
    | exact?
  exact ht.integrableOn

theorem schwartz_abel_square (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    rightAbel (rightAbel f) x = rightPrimitive f x :=
  rightAbel_square_of_tail f x f.continuous (schwartz_translated_tail f x)

-- Continuity of the actual squared-radius profile, including at zero.
theorem schwartz_sqrt_continuous (f : 𝓢(ℝ, ℝ)) :
    Continuous (fun x : ℝ => f (Real.sqrt x)) :=
  f.continuous.comp Real.continuous_sqrt

#print axioms schwartz_translated_tail
#print axioms schwartz_abel_square
#print axioms schwartz_sqrt_continuous
end SchwartzTail


section SquaredRadiusRegularity
open scoped SchwartzMap

-- Differentiating reflection gives oddness of the derivative.
theorem even_schwartz_deriv_odd (f : 𝓢(ℝ, ℝ))
    (he : ∀ y : ℝ, f (-y) = f y) (x : ℝ) :
    deriv (fun y : ℝ => f y) (-x) = - deriv (fun y : ℝ => f y) x := by
  have hn : HasDerivAt (fun y : ℝ => -y) (-1) x := by
    change HasDerivAt (fun y : ℝ => -(id y)) (-1) x
    exact (hasDerivAt_id x).neg
  have h := (f.hasDerivAt (-x)).comp x hn
  have heq : (fun y : ℝ => f (-y)) = (fun y : ℝ => f y) := funext he
  change HasDerivAt (fun y : ℝ => f (-y)) (deriv (fun y : ℝ => f y) (-x) * -1) x at h
  rw [heq] at h
  have hd := h.unique (f.hasDerivAt x)
  linarith

theorem even_schwartz_deriv_zero (f : 𝓢(ℝ, ℝ))
    (he : ∀ y : ℝ, f (-y) = f y) :
    deriv (fun y : ℝ => f y) 0 = 0 := by
  have h := even_schwartz_deriv_odd f he 0
  rw [neg_zero] at h
  linarith

-- Chain rule on the open positive half-line, not at its boundary.
theorem schwartz_sqrt_hasDerivAt (f : 𝓢(ℝ, ℝ)) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => f (Real.sqrt y))
      (deriv (fun y : ℝ => f y) (Real.sqrt x) / (2 * Real.sqrt x)) x := by
  have h := (f.hasDerivAt (Real.sqrt x)).comp x
    (Real.hasDerivAt_sqrt (ne_of_gt hx))
  change HasDerivAt (fun y : ℝ => f (Real.sqrt y))
    (deriv (fun y : ℝ => f y) (Real.sqrt x) * (1 / (2 * Real.sqrt x))) x at h
  convert h using 1 <;> ring

#print axioms even_schwartz_deriv_odd
#print axioms even_schwartz_deriv_zero
#print axioms schwartz_sqrt_hasDerivAt
end SquaredRadiusRegularity


section SquaredRadiusBoundary
open Set Filter
open scoped SchwartzMap Topology

-- The square root approaches zero through strictly positive values.
theorem sqrt_tendsto_right_zero :
    Tendsto Real.sqrt (𝓝[Ioi (0:ℝ)] 0) (𝓝[Ioi (0:ℝ)] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : ContinuousAt Real.sqrt (0:ℝ) := Real.continuous_sqrt.continuousAt
    have ht : Tendsto Real.sqrt (𝓝 (0:ℝ)) (𝓝 (Real.sqrt 0)) := hc
    simpa only [Real.sqrt_zero] using ht.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact Real.sqrt_pos.2 hx

-- Actual second derivative of a Schwartz function, via its Schwartz derivative.
theorem schwartz_second_hasDerivAt (f : 𝓢(ℝ, ℝ)) :
    HasDerivAt (deriv (fun y : ℝ => f y))
      (deriv (deriv (fun y : ℝ => f y)) 0) 0 := by
  let fp := SchwartzMap.derivCLM ℝ ℝ f
  have hfp : (fun x : ℝ => fp x) = deriv (fun y : ℝ => f y) := by
    funext x
    exact SchwartzMap.derivCLM_apply ℝ f x
  have h := fp.hasDerivAt 0
  change HasDerivAt (fun x : ℝ => fp x)
    (deriv (fun x : ℝ => fp x) 0) 0 at h
  rwa [hfp] at h

theorem even_schwartz_sqrt_deriv_limit (f : 𝓢(ℝ, ℝ))
    (he : ∀ y : ℝ, f (-y) = f y) :
    Tendsto (fun x : ℝ => deriv (fun y : ℝ => f (Real.sqrt y)) x)
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (deriv (deriv (fun y : ℝ => f y)) 0 / 2)) := by
  have hd := (schwartz_second_hasDerivAt f).hasDerivWithinAt
    (s := Ioi (0:ℝ))
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp hd
  have hz := even_schwartz_deriv_zero f he
  have hq : Tendsto (fun r : ℝ => deriv (fun y : ℝ => f y) r / r)
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (deriv (deriv (fun y : ℝ => f y)) 0)) := by
    convert hs using 1
    funext r
    simp [slope_def_field, hz]
  have h := (hq.comp sqrt_tendsto_right_zero).div_const 2
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [(schwartz_sqrt_hasDerivAt f x hx).deriv]
  change deriv (fun y : ℝ => f y) (Real.sqrt x) / Real.sqrt x / 2 =
    deriv (fun y : ℝ => f y) (Real.sqrt x) / (2 * Real.sqrt x)
  ring

theorem even_schwartz_sqrt_right_derivative (f : 𝓢(ℝ, ℝ))
    (he : ∀ y : ℝ, f (-y) = f y) :
    HasDerivWithinAt (fun x : ℝ => f (Real.sqrt x))
      (deriv (deriv (fun y : ℝ => f y)) 0 / 2) (Ici (0:ℝ)) 0 := by
  apply hasDerivWithinAt_Ici_of_tendsto_deriv
    (s := Ioi (0:ℝ))
  · intro x hx
    exact (schwartz_sqrt_hasDerivAt f x hx).differentiableAt.differentiableWithinAt
  · exact (schwartz_sqrt_continuous f).continuousAt.continuousWithinAt
  · exact self_mem_nhdsWithin
  · exact even_schwartz_sqrt_deriv_limit f he

#print axioms sqrt_tendsto_right_zero
#print axioms schwartz_second_hasDerivAt
#print axioms even_schwartz_sqrt_deriv_limit
#print axioms even_schwartz_sqrt_right_derivative
end SquaredRadiusBoundary


section SquaredRadiusIntegrability
open MeasureTheory Set
open scoped SchwartzMap

-- Actual squared-radius profile, rather than a separate Schwartz hypothesis.
theorem schwartz_sqrt_integrableOn (f : 𝓢(ℝ, ℝ)) :
    IntegrableOn (fun x : ℝ => f (Real.sqrt x)) (Ioi (0:ℝ)) := by
  have hw : Integrable (fun r : ℝ => ‖r‖ * ‖f r‖) := by
    simpa only [pow_one] using f.integrable_pow_mul volume 1
  have hr : IntegrableOn (fun r : ℝ => r * f r) (Ioi (0:ℝ)) := by
    apply hw.integrableOn.mono' 
    · exact (continuous_id.mul f.continuous).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact le_of_eq (norm_mul r (f r))
  apply (integrableOn_Ioi_comp_rpow_iff'
    (fun x : ℝ => f (Real.sqrt x)) (p := (2:ℝ)) (by norm_num)).1
  apply hr.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hrp : 0 < r := hr
  simp only [show (2:ℝ)-1=1 by norm_num, Real.rpow_one, Real.rpow_two,
    smul_eq_mul, Real.sqrt_sq_eq_abs, abs_of_pos hrp]

#print axioms schwartz_sqrt_integrableOn
end SquaredRadiusIntegrability


section ArbitraryDerivativeParity
open scoped SchwartzMap

-- Reflection parity is propagated by differentiation for either parity sign.
theorem schwartz_deriv_reflection (f : 𝓢(ℝ, ℝ)) (c : ℝ)
    (he : ∀ y : ℝ, f (-y) = c * f y) (x : ℝ) :
    deriv (fun y : ℝ => f y) (-x) =
      -c * deriv (fun y : ℝ => f y) x := by
  have hn : HasDerivAt (fun y : ℝ => -y) (-1) x := by
    change HasDerivAt (fun y : ℝ => -(id y)) (-1) x
    exact (hasDerivAt_id x).neg
  have h := (f.hasDerivAt (-x)).comp x hn
  change HasDerivAt (fun y : ℝ => f (-y))
    (deriv (fun y : ℝ => f y) (-x) * -1) x at h
  have heq : (fun y : ℝ => f (-y)) = (fun y : ℝ => c * f y) := funext he
  rw [heq] at h
  have hc := (f.hasDerivAt x).const_mul c
  have hd := h.unique hc
  linarith

-- Recursion takes actual Schwartz derivatives, not a postulated derivative chain.
noncomputable def schwartzNthDeriv (f : 𝓢(ℝ, ℝ)) : ℕ → 𝓢(ℝ, ℝ)
  | 0 => f
  | n+1 => SchwartzMap.derivCLM ℝ ℝ (schwartzNthDeriv f n)

theorem schwartzNthDeriv_succ_apply (f : 𝓢(ℝ, ℝ)) (n : ℕ) (x : ℝ) :
    schwartzNthDeriv f (n+1) x =
      deriv (fun y : ℝ => schwartzNthDeriv f n y) x := by
  exact SchwartzMap.derivCLM_apply ℝ (schwartzNthDeriv f n) x

theorem even_schwartz_nth_reflection (f : 𝓢(ℝ, ℝ))
    (he : ∀ y : ℝ, f (-y) = f y) (n : ℕ) (x : ℝ) :
    schwartzNthDeriv f n (-x) = (-1 : ℝ)^n * schwartzNthDeriv f n x := by
  induction n generalizing x with
  | zero => simpa [schwartzNthDeriv] using he x
  | succ n ih =>
    rw [schwartzNthDeriv_succ_apply, schwartzNthDeriv_succ_apply]
    rw [schwartz_deriv_reflection (schwartzNthDeriv f n) ((-1 : ℝ)^n) ih x]
    rw [pow_succ]
    ring

theorem even_schwartz_odd_nth_zero (f : 𝓢(ℝ, ℝ))
    (he : ∀ y : ℝ, f (-y) = f y) (n : ℕ) :
    schwartzNthDeriv f (2*n+1) 0 = 0 := by
  have h := even_schwartz_nth_reflection f he (2*n+1) 0
  rw [neg_zero, pow_add, pow_mul] at h
  norm_num at h
  linarith

#print axioms schwartz_deriv_reflection
#print axioms schwartzNthDeriv_succ_apply
#print axioms even_schwartz_nth_reflection
#print axioms even_schwartz_odd_nth_zero
end ArbitraryDerivativeParity


section NonsingularRadialDerivative
open MeasureTheory Set intervalIntegral
open scoped SchwartzMap

-- Actual integral operator on real-valued profiles.
noncomputable def radialDerivativeOp (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1/2 : ℝ) * ∫ s in (0:ℝ)..1, deriv (deriv f) (s*r)

theorem radialDerivativeOp_zero (f : ℝ → ℝ) :
    radialDerivativeOp f 0 = deriv (deriv f) 0 / 2 := by
  simp [radialDerivativeOp, intervalIntegral.integral_const]
  ring

theorem even_schwartz_second_even (f : 𝓢(ℝ, ℝ))
    (he : ∀ y : ℝ, f (-y) = f y) (x : ℝ) :
    deriv (deriv (fun y : ℝ => f y)) (-x) =
      deriv (deriv (fun y : ℝ => f y)) x := by
  let fp := SchwartzMap.derivCLM ℝ ℝ f
  have hfp : (fun x : ℝ => fp x) = deriv (fun y : ℝ => f y) := by
    funext x
    exact SchwartzMap.derivCLM_apply ℝ f x
  have hp : ∀ y : ℝ, fp (-y) = (-1:ℝ) * fp y := by
    intro y
    change (fun x : ℝ => fp x) (-y) = (-1:ℝ) * (fun x : ℝ => fp x) y
    rw [hfp]
    simpa using even_schwartz_deriv_odd f he y
  have h := schwartz_deriv_reflection fp (-1) hp x
  rw [hfp] at h
  simpa using h

theorem radialDerivativeOp_even (f : 𝓢(ℝ, ℝ))
    (he : ∀ y : ℝ, f (-y) = f y) (r : ℝ) :
    radialDerivativeOp (fun y : ℝ => f y) (-r) =
      radialDerivativeOp (fun y : ℝ => f y) r := by
  unfold radialDerivativeOp
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  change deriv (deriv (fun y : ℝ => f y)) (s * -r) =
    deriv (deriv (fun y : ℝ => f y)) (s * r)
  rw [mul_neg, even_schwartz_second_even f he]

-- Fundamental theorem of calculus applied to s ↦ f'(s*r).
theorem radialDerivativeOp_mul (f : 𝓢(ℝ, ℝ))
    (he : ∀ y : ℝ, f (-y) = f y) (r : ℝ) :
    2*r*radialDerivativeOp (fun y : ℝ => f y) r =
      deriv (fun y : ℝ => f y) r := by
  let fp := SchwartzMap.derivCLM ℝ ℝ f
  let fpp := SchwartzMap.derivCLM ℝ ℝ fp
  have hfp : (fun x : ℝ => fp x) = deriv (fun y : ℝ => f y) := by
    funext x
    exact SchwartzMap.derivCLM_apply ℝ f x
  have hfpp : (fun x : ℝ => fpp x) = deriv (fun y : ℝ => fp y) := by
    funext x
    exact SchwartzMap.derivCLM_apply ℝ fp x
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => fp (s*r))
      (r*fpp (s*r)) s := by
    intro s
    have hi : HasDerivAt (fun s : ℝ => s*r) r s := by
      convert (hasDerivAt_id s).mul_const r using 1 <;> simp
    have hh := (fp.hasDerivAt (s*r)).comp s hi
    change HasDerivAt (fun s : ℝ => fp (s*r))
      (deriv (fun y : ℝ => fp y) (s*r)*r) s at hh
    rw [← hfpp] at hh
    convert hh using 1 <;> ring
  have hc : Continuous (fun s : ℝ => r*fpp (s*r)) := by
    exact continuous_const.mul (fpp.continuous.comp (continuous_id.mul continuous_const))
  have hFTC : (∫ s in (0:ℝ)..1, r*fpp (s*r)) = fp r - fp 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hd s) (hc.intervalIntegrable 0 1)
    simpa only [one_mul, zero_mul] using h
  rw [intervalIntegral.integral_const_mul] at hFTC
  have hz : fp 0 = 0 := by
    change (fun x : ℝ => fp x) 0 = 0
    rw [hfp]
    exact even_schwartz_deriv_zero f he
  rw [hz, sub_zero] at hFTC
  unfold radialDerivativeOp
  rw [← hfp, ← hfpp]
  change 2*r*((1/2 : ℝ)*(∫ s in (0:ℝ)..1, fpp (s*r))) = fp r
  linarith

-- The squared-radius derivative is represented by the nonsingular operator
-- everywhere on the closed positive half-line.
theorem schwartz_sqrt_derivWithin_radialOp (f : 𝓢(ℝ, ℝ))
    (he : ∀ y : ℝ, f (-y) = f y) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivWithinAt (fun y : ℝ => f (Real.sqrt y))
      (radialDerivativeOp (fun y : ℝ => f y) (Real.sqrt x))
      (Ici (0:ℝ)) x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [Real.sqrt_zero, radialDerivativeOp_zero]
    exact even_schwartz_sqrt_right_derivative f he
  · have hm := radialDerivativeOp_mul f he (Real.sqrt x)
    have hn : 2*Real.sqrt x ≠ 0 := mul_ne_zero (by norm_num)
      (ne_of_gt (Real.sqrt_pos.2 h))
    have hh : deriv (fun y : ℝ => f y) (Real.sqrt x) /
        (2*Real.sqrt x) = radialDerivativeOp (fun y : ℝ => f y) (Real.sqrt x) := by
      apply (div_eq_iff hn).2
      linarith
    rw [← hh]
    exact (schwartz_sqrt_hasDerivAt f x h).hasDerivWithinAt

#print axioms radialDerivativeOp_zero
#print axioms even_schwartz_second_even
#print axioms radialDerivativeOp_even
#print axioms radialDerivativeOp_mul
#print axioms schwartz_sqrt_derivWithin_radialOp
end NonsingularRadialDerivative


section WeightedRadialDifferentiation
open MeasureTheory Set Filter intervalIntegral
open scoped SchwartzMap Topology Interval

-- A general weighted integral: no derivative identity is assumed.
noncomputable def weightedRadialIntegral (w h : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..1, w s * h (s*r)

-- Dominated differentiation using the scalar interval-integral theorem
-- in Mathlib/Analysis/Calculus/ParametricIntervalIntegral.lean (v4.35.0).
theorem weightedRadialIntegral_hasDerivAt (w : ℝ → ℝ)
    (hw : Continuous w) (f : 𝓢(ℝ, ℝ)) (r : ℝ) :
    HasDerivAt (weightedRadialIntegral w (fun y : ℝ => f y))
      (weightedRadialIntegral (fun s : ℝ => w s * s)
        (fun y : ℝ => SchwartzMap.derivCLM ℝ ℝ f y) r) r := by
  let fp := SchwartzMap.derivCLM ℝ ℝ f
  let F : ℝ → ℝ → ℝ := fun x s => w s * f (s*x)
  let F' : ℝ → ℝ → ℝ := fun x s => (w s*s)*fp (s*x)
  let B : ℝ := SchwartzMap.seminorm ℝ 0 0 fp
  let bound : ℝ → ℝ := fun s => ‖w s*s‖ * B
  have hF : ∀ x : ℝ, Continuous (F x) := by
    intro x
    exact hw.mul (f.continuous.comp (continuous_id.mul continuous_const))
  have hF' : ∀ x : ℝ, Continuous (F' x) := by
    intro x
    exact (hw.mul continuous_id).mul
      (fp.continuous.comp (continuous_id.mul continuous_const))
  have hb : ∀ s x : ℝ, ‖F' x s‖ ≤ bound s := by
    intro s x
    change ‖(w s*s)*fp (s*x)‖ ≤ ‖w s*s‖ * B
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact SchwartzMap.norm_le_seminorm ℝ fp (s*x)
  have hd : ∀ s x : ℝ, HasDerivAt (fun y : ℝ => F y s) (F' x s) x := by
    intro s x
    have hi : HasDerivAt (fun y : ℝ => s*y) s x := by
      convert (hasDerivAt_id x).const_mul s using 1 <;> simp
    have hh := ((f.hasDerivAt (s*x)).comp x hi).const_mul (w s)
    change HasDerivAt (fun y : ℝ => w s * f (s*y))
      (w s * (deriv (fun y : ℝ => f y) (s*x)*s)) x at hh
    have hp : fp (s*x) = deriv (fun y : ℝ => f y) (s*x) :=
      SchwartzMap.derivCLM_apply ℝ f (s*x)
    change HasDerivAt (fun y : ℝ => w s * f (s*y)) ((w s*s)*fp (s*x)) x
    rw [hp]
    convert hh using 1 <;> ring
  have hbc : Continuous bound := (hw.mul continuous_id).norm.mul continuous_const
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := bound) (a := (0:ℝ)) (b := (1:ℝ))
    (μ := volume) (s := Set.univ) (x₀ := r)
    (Filter.univ_mem : Set.univ ∈ 𝓝 r)
    (Filter.Eventually.of_forall (fun x => (hF x).aestronglyMeasurable))
    ((hF r).intervalIntegrable 0 1)
    ((hF' r).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun s _ x _ => hb s x))
    (hbc.intervalIntegrable 0 1)
    (Filter.Eventually.of_forall (fun s _ x _ => hd s x))
  exact h.2

-- Actual arbitrary-order differentiation of the weighted integral.
-- The induction uses the proved derivative theorem, not a derivative-chain premise.
theorem weightedRadialIntegral_iteratedDeriv (w : ℝ → ℝ)
    (hw : Continuous w) (f : 𝓢(ℝ, ℝ)) (n : ℕ) :
    iteratedDeriv n (weightedRadialIntegral w (fun y : ℝ => f y)) =
      weightedRadialIntegral (fun s : ℝ => w s * s^n)
        (fun y : ℝ => schwartzNthDeriv f n y) := by
  induction n with
  | zero =>
    simp [schwartzNthDeriv]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext r
    have hc : Continuous (fun s : ℝ => w s*s^n) :=
      hw.mul (continuous_id.pow n)
    rw [(weightedRadialIntegral_hasDerivAt _ hc (schwartzNthDeriv f n) r).deriv]
    unfold weightedRadialIntegral
    apply intervalIntegral.integral_congr
    intro s hs
    change (w s*s^n*s)*SchwartzMap.derivCLM ℝ ℝ (schwartzNthDeriv f n) (s*r) =
      (w s*s^(n+1))*schwartzNthDeriv f (n+1) (s*r)
    rw [pow_succ]
    change (w s*s^n*s)*SchwartzMap.derivCLM ℝ ℝ (schwartzNthDeriv f n) (s*r) =
      (w s*(s^n*s))*SchwartzMap.derivCLM ℝ ℝ (schwartzNthDeriv f n) (s*r)
    ring

-- Differentiate the original L operator at every order.
theorem radialDerivativeOp_iteratedDeriv (f : 𝓢(ℝ, ℝ)) (n : ℕ) :
    iteratedDeriv n (radialDerivativeOp (fun y : ℝ => f y)) =
      weightedRadialIntegral (fun s : ℝ => (1/2 : ℝ)*s^n)
        (fun y : ℝ => schwartzNthDeriv (schwartzNthDeriv f 2) n y) := by
  have hf : (fun y : ℝ => schwartzNthDeriv f 2 y) =
      deriv (deriv (fun y : ℝ => f y)) := by
    funext y
    rw [show (2:ℕ) = 1+1 by norm_num, schwartzNthDeriv_succ_apply]
    have h : (fun z : ℝ => schwartzNthDeriv f 1 z) =
        deriv (fun z : ℝ => f z) := by
      funext z
      exact SchwartzMap.derivCLM_apply ℝ f z
    rw [h]
  have hL : radialDerivativeOp (fun y : ℝ => f y) =
      weightedRadialIntegral (fun _ : ℝ => (1/2 : ℝ))
        (fun y : ℝ => schwartzNthDeriv f 2 y) := by
    funext r
    unfold radialDerivativeOp weightedRadialIntegral
    rw [hf, intervalIntegral.integral_const_mul]
  rw [hL]
  exact weightedRadialIntegral_iteratedDeriv _ continuous_const _ n

#print axioms weightedRadialIntegral_hasDerivAt
#print axioms weightedRadialIntegral_iteratedDeriv
#print axioms radialDerivativeOp_iteratedDeriv
end WeightedRadialDifferentiation


section RadialSmoothness
open scoped SchwartzMap

-- The previously verified all-order identity now proves actual smoothness.
theorem weightedRadialIntegral_smooth (w : ℝ → ℝ) (hw : Continuous w)
    (f : 𝓢(ℝ, ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (weightedRadialIntegral w (fun y : ℝ => f y)) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n hn
  rw [weightedRadialIntegral_iteratedDeriv w hw f n]
  have hc : Continuous (fun s : ℝ => w s*s^n) :=
    hw.mul (continuous_id.pow n)
  intro r
  exact (weightedRadialIntegral_hasDerivAt _ hc (schwartzNthDeriv f n) r).differentiableAt

theorem radialDerivativeOp_smooth (f : 𝓢(ℝ, ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (radialDerivativeOp (fun y : ℝ => f y)) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n hn
  rw [radialDerivativeOp_iteratedDeriv f n]
  have hc : Continuous (fun s : ℝ => (1/2 : ℝ)*s^n) :=
    continuous_const.mul (continuous_id.pow n)
  intro r
  exact (weightedRadialIntegral_hasDerivAt _ hc
    (schwartzNthDeriv (schwartzNthDeriv f 2) n) r).differentiableAt

#print axioms weightedRadialIntegral_smooth
#print axioms radialDerivativeOp_smooth
end RadialSmoothness

section DetectionBounds
open scoped BigOperators

-- Dimension- and cardinality-independent deterministic stability of the
-- finite signed quadratic form; no statistical or spectral premise assumed.
theorem finiteQuadraticForm_stability {n : ℕ} (a : Fin n → ℝ)
    (K J : Fin n → Fin n → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (ha : (∑ i, |a i|) ≤ 1)
    (hK : ∀ i j, |K i j - J i j| ≤ δ) :
    |(∑ i, ∑ j, a i*a j*K i j) - (∑ i, ∑ j, a i*a j*J i j)| ≤ δ := by
  classical
  have hs : (∑ i, ∑ j, a i*a j*K i j) - (∑ i, ∑ j, a i*a j*J i j) =
      ∑ i, ∑ j, a i*a j*(K i j - J i j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hs]
  have hpos : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hsq : (∑ i, |a i|) * (∑ i, |a i|) ≤ 1 := by
    simpa using mul_le_mul ha ha hpos (by norm_num : (0:ℝ) ≤ 1)
  calc
    _ ≤ ∑ i, |∑ j, a i*a j*(K i j - J i j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |a i*a j*(K i j - J i j)| := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |a i| * |a j| * δ := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hK i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (∑ i, |a i|) * (∑ i, |a i|) * δ := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ δ := by simpa using mul_le_mul_of_nonneg_right hsq hδ

-- Exact sufficient separation condition for the scalar error envelope.
-- Does not assert the analytic envelope itself.
theorem translated_witness_threshold (b C1 C2 R Q : ℝ)
    (hb : 0 < b) (hR : 0 < R)
    (h1 : 16*C1 ≤ b*R) (h2 : 16*C2 ≤ b*R^2)
    (hQ : |Q+b/4| ≤ C1/R+C2/R^2) :
    Q ≤ -b/8 := by
  have hR2 : 0 < R^2 := by positivity
  have hc1 : C1/R ≤ b/16 := (div_le_iff₀ hR).2 (by linarith)
  have hc2 : C2/R^2 ≤ b/16 := (div_le_iff₀ hR2).2 (by linarith)
  have hh := (le_abs_self (Q+b/4)).trans hQ
  linarith

-- Scalar frequency packing estimate: if A^(8m) * eps = 1 and R <= A^2,
-- then eps * R^(2m) <= sqrt eps. This is the exact exponent identity behind
-- the adjacent-capacity perturbation argument, expressed without real rpow.
theorem adjacent_frequency_power_bound (m : ℕ) (eps A R : ℝ)
    (he : 0 < eps) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hRA : R ≤ A^2) (hscale : eps * A^(8*m) = 1) :
    (eps * R^(2*m))^2 ≤ eps := by
  have hpow : R^(2*m) ≤ (A^2)^(2*m) := pow_le_pow_left₀ hR hRA _
  have hnon : 0 ≤ eps*R^(2*m) := by positivity
  have hle : eps*R^(2*m) ≤ eps*(A^2)^(2*m) :=
    mul_le_mul_of_nonneg_left hpow he.le
  calc
    _ ≤ (eps*(A^2)^(2*m))^2 := pow_le_pow_left₀ hnon hle _
    _ = eps*(eps*A^(8*m)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have hn : 2 * (2*m*2) = 8*m := by omega
      rw [hn]
      ring
    _ = eps := by rw [hscale, mul_one]

#print axioms finiteQuadraticForm_stability
#print axioms translated_witness_threshold
#print axioms adjacent_frequency_power_bound
end DetectionBounds


section SchwartzRadialClosure
open scoped SchwartzMap
open Set

-- Multiplication by the coordinate, differentiated to arbitrary order.
-- The proof uses the product rule, not a singular quotient formula.
theorem iteratedDeriv_coordinate_mul_succ (h : ℝ → ℝ)
    (hd : ∀ n : ℕ, Differentiable ℝ (iteratedDeriv n h)) (n : ℕ) :
    iteratedDeriv (n+1) (fun x : ℝ => x*h x) =
      fun x => x*iteratedDeriv (n+1) h x + ((n+1:ℕ):ℝ)*iteratedDeriv n h x := by
  induction n with
  | zero =>
    funext x
    simp only [Nat.zero_add, iteratedDeriv_one, iteratedDeriv_zero, Nat.cast_one, one_mul]
    have hh : DifferentiableAt ℝ h x := by
      simpa only [iteratedDeriv_zero] using hd 0 x
    have H := ((hasDerivAt_id x).mul hh.hasDerivAt).deriv
    change deriv (fun y : ℝ => y*h y) x = 1*h x+x*deriv h x at H
    rw [H]
    ring
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have H : HasDerivAt
        (fun y : ℝ => y*iteratedDeriv (n+1) h y + ((n+1:ℕ):ℝ)*iteratedDeriv n h y)
        (1*iteratedDeriv (n+1) h x + x*deriv (iteratedDeriv (n+1) h) x +
          ((n+1:ℕ):ℝ)*deriv (iteratedDeriv n h) x) x :=
      ((hasDerivAt_id x).mul (hd (n+1) x).hasDerivAt).add
        ((hd n x).hasDerivAt.const_mul ((n+1:ℕ):ℝ))
    rw [H.deriv]
    simp only [← iteratedDeriv_succ, Nat.cast_succ, Nat.cast_add, Nat.cast_one]
    ring

-- A continuous quotient by the coordinate inherits any weighted zeroth-order
-- bound on the product: compactness controls the origin, and |r|>=1 the tail.
theorem continuous_coordinate_division_bound (u : ℝ → ℝ) (hu : Continuous u)
    (k : ℕ) (C : ℝ) (hb : ∀ r : ℝ, ‖r‖^k * ‖r*u r‖ ≤ C) :
    ∃ B : ℝ, ∀ r : ℝ, ‖r‖^k * ‖u r‖ ≤ B := by
  have hc : Continuous (fun r : ℝ => ‖r‖^k * ‖u r‖) :=
    (continuous_norm.pow k).mul hu.norm
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).bddAbove_image hc.continuousOn
  refine ⟨max M C, ?_⟩
  intro r
  by_cases hr : ‖r‖ ≤ 1
  · have hr' : r ∈ Icc (-1:ℝ) 1 := by
      rw [Real.norm_eq_abs] at hr
      exact abs_le.mp hr
    have hm : ‖r‖^k * ‖u r‖ ≤ M :=
      hM (Set.mem_image_of_mem (fun x : ℝ => ‖x‖^k * ‖u x‖) hr')
    exact hm.trans (le_max_left _ _)
  · have hge : 1 ≤ ‖r‖ := le_of_lt (lt_of_not_ge hr)
    have hle : ‖u r‖ ≤ ‖r*u r‖ := by
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hge (norm_nonneg (u r))
    exact (mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg _) _)).trans
      ((hb r).trans (le_max_right _ _))

-- Full weighted derivative estimates, by induction on derivative order.
theorem smooth_coordinate_division_decay (h : ℝ → ℝ) (g : 𝓢(ℝ, ℝ))
    (hd : ∀ n : ℕ, Differentiable ℝ (iteratedDeriv n h))
    (hg : ∀ r : ℝ, r*h r = g r) (n : ℕ) :
    ∀ k : ℕ, ∃ C : ℝ, ∀ r : ℝ, ‖r‖^k * ‖iteratedDeriv n h r‖ ≤ C := by
  have hfun : (fun r : ℝ => r*h r) = (fun r : ℝ => g r) := funext hg
  induction n with
  | zero =>
    intro k
    obtain ⟨C, hC, hb⟩ := g.decay k 0
    apply continuous_coordinate_division_bound _ (hd 0).continuous k C
    intro r
    simpa only [iteratedDeriv_zero, hg, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hb r
  | succ n ih =>
    intro k
    obtain ⟨C,hC,hgC⟩ := g.decay k (n+1)
    obtain ⟨B,hB⟩ := ih k
    apply continuous_coordinate_division_bound _ (hd (n+1)).continuous k
      (C+((n+1:ℕ):ℝ)*B)
    intro r
    have hrel : iteratedDeriv (n+1) (fun y : ℝ => g y) r =
        r*iteratedDeriv (n+1) h r + ((n+1:ℕ):ℝ)*iteratedDeriv n h r := by
      rw [← hfun]
      exact congrFun (iteratedDeriv_coordinate_mul_succ h hd n) r
    have hEq : r*iteratedDeriv (n+1) h r =
        iteratedDeriv (n+1) (fun y : ℝ => g y) r -
          ((n+1:ℕ):ℝ)*iteratedDeriv n h r := by linarith
    rw [hEq]
    calc
      _ ≤ ‖r‖^k * (‖iteratedDeriv (n+1) (fun y : ℝ => g y) r‖ +
          ‖((n+1:ℕ):ℝ)*iteratedDeriv n h r‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg (norm_nonneg _) _)
      _ = ‖r‖^k * ‖iteratedDeriv (n+1) (fun y : ℝ => g y) r‖ +
          ((n+1:ℕ):ℝ)*(‖r‖^k * ‖iteratedDeriv n h r‖) := by
        rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        ring
      _ ≤ C+((n+1:ℕ):ℝ)*B := add_le_add
        (by simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hgC r)
        (mul_le_mul_of_nonneg_left (hB r) (Nat.cast_nonneg _))

theorem radialDerivativeOp_differentiable_iterated (f : 𝓢(ℝ, ℝ)) (n : ℕ) :
    Differentiable ℝ (iteratedDeriv n (radialDerivativeOp (fun y : ℝ => f y))) := by
  rw [radialDerivativeOp_iteratedDeriv f n]
  have hc : Continuous (fun s : ℝ => (1/2 : ℝ)*s^n) :=
    continuous_const.mul (continuous_id.pow n)
  intro r
  exact (weightedRadialIntegral_hasDerivAt _ hc
    (schwartzNthDeriv (schwartzNthDeriv f 2) n) r).differentiableAt

-- Actual Schwartz object, not merely a conditional decay estimate.
noncomputable def radialDerivativeSchwartz (f : 𝓢(ℝ, ℝ))
    (he : ∀ y : ℝ, f (-y) = f y) : 𝓢(ℝ, ℝ) where
  toFun := radialDerivativeOp (fun y : ℝ => f y)
  smooth' := radialDerivativeOp_smooth f
  decay' := by
    intro k n
    let g : 𝓢(ℝ, ℝ) := (1/2 : ℝ) • SchwartzMap.derivCLM ℝ ℝ f
    have hg : ∀ r : ℝ, r*radialDerivativeOp (fun y : ℝ => f y) r = g r := by
      intro r
      have hh := radialDerivativeOp_mul f he r
      change r*radialDerivativeOp (fun y : ℝ => f y) r =
        (1/2:ℝ)*SchwartzMap.derivCLM ℝ ℝ f r
      rw [SchwartzMap.derivCLM_apply]
      linarith
    obtain ⟨C,hC⟩ := smooth_coordinate_division_decay
      (radialDerivativeOp (fun y : ℝ => f y)) g
      (radialDerivativeOp_differentiable_iterated f) hg n k
    refine ⟨C, ?_⟩
    intro r
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC r

theorem radialDerivativeSchwartz_even (f : 𝓢(ℝ, ℝ))
    (he : ∀ y : ℝ, f (-y) = f y) (r : ℝ) :
    radialDerivativeSchwartz f he (-r) = radialDerivativeSchwartz f he r :=
  radialDerivativeOp_even f he r

-- The actual operator can be iterated indefinitely in the even Schwartz class.
def EvenSchwartzProfile := {f : 𝓢(ℝ, ℝ) // ∀ y : ℝ, f (-y) = f y}

noncomputable def evenRadialStep (f : EvenSchwartzProfile) : EvenSchwartzProfile :=
  ⟨radialDerivativeSchwartz f.1 f.2, radialDerivativeSchwartz_even f.1 f.2⟩

noncomputable def evenRadialIterate (f : EvenSchwartzProfile) : ℕ → EvenSchwartzProfile
  | 0 => f
  | n+1 => evenRadialStep (evenRadialIterate f n)

-- Every iterate gives the actual derivative of its squared-radius profile,
-- including at the boundary x=0, with no assumed derivative chain.
theorem evenRadialIterate_sqrt_derivative (f : EvenSchwartzProfile) (n : ℕ)
    (x : ℝ) (hx : 0 ≤ x) :
    HasDerivWithinAt (fun y : ℝ => (evenRadialIterate f n).1 (Real.sqrt y))
      ((evenRadialIterate f (n+1)).1 (Real.sqrt x)) (Ici (0:ℝ)) x :=
  schwartz_sqrt_derivWithin_radialOp (evenRadialIterate f n).1 (evenRadialIterate f n).2 x hx

#print axioms iteratedDeriv_coordinate_mul_succ
#print axioms continuous_coordinate_division_bound
#print axioms smooth_coordinate_division_decay
#print axioms radialDerivativeOp_differentiable_iterated
#print axioms radialDerivativeSchwartz
#print axioms radialDerivativeSchwartz_even
#print axioms evenRadialIterate_sqrt_derivative
end SchwartzRadialClosure


section ActualHalfLineInversion
open MeasureTheory Set Filter
open scoped SchwartzMap Topology

-- A genuine signed chain built from the even Schwartz operator.
noncomputable def signedRadialProfile (f : EvenSchwartzProfile) (n : ℕ) (x : ℝ) : ℝ :=
  (-1:ℝ)^n * (evenRadialIterate f n).1 (Real.sqrt x)

theorem signedRadialProfile_continuous (f : EvenSchwartzProfile) (n : ℕ) :
    Continuous (signedRadialProfile f n) :=
  continuous_const.mul (schwartz_sqrt_continuous (evenRadialIterate f n).1)

theorem signedRadialProfile_integrable (f : EvenSchwartzProfile) (n : ℕ) :
    IntegrableOn (signedRadialProfile f n) (Ioi (0:ℝ)) := by
  exact (schwartz_sqrt_integrableOn (evenRadialIterate f n).1).const_mul _

theorem signedRadialProfile_hasDerivAt (f : EvenSchwartzProfile) (n : ℕ)
    (x : ℝ) (hx : 0 < x) :
    HasDerivAt (signedRadialProfile f n) (-signedRadialProfile f (n+1) x) x := by
  have hh := evenRadialIterate_sqrt_derivative f n x hx.le
  have hm : Ici (0:ℝ) ∈ 𝓝 x := Ici_mem_nhds hx
  have h := (hh.hasDerivAt hm).const_mul ((-1:ℝ)^n)
  have heq : (-1:ℝ)^n * (evenRadialIterate f (n+1)).1 (Real.sqrt x) = -signedRadialProfile f (n+1) x := by
    simp only [signedRadialProfile, pow_succ]
    ring
  rw [heq] at h
  exact h

theorem signedRadialProfile_tendsto_zero (f : EvenSchwartzProfile) (n : ℕ) :
    Tendsto (signedRadialProfile f n) atTop (𝓝 0) := by
  apply tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (a := (0:ℝ)) (f' := fun x => -signedRadialProfile f (n+1) x)
  · intro x hx
    exact signedRadialProfile_hasDerivAt f n x hx
  · exact (signedRadialProfile_integrable f (n+1)).neg
  · exact signedRadialProfile_integrable f n

-- The original derivative-chain premise is discharged for every x>=0.
theorem signedRadialProfile_primitive (f : EvenSchwartzProfile) (n : ℕ)
    (x : ℝ) (hx : 0 ≤ x) :
    rightPrimitive (signedRadialProfile f (n+1)) x = signedRadialProfile f n x := by
  have hi : IntegrableOn (signedRadialProfile f (n+1)) (Ioi x) :=
    (signedRadialProfile_integrable f (n+1)).mono_set (fun t ht => lt_of_le_of_lt hx ht)
  have h := improper_signed_derivative (signedRadialProfile f n)
    (fun t => -signedRadialProfile f (n+1) t) x
    (signedRadialProfile_continuous f n).continuousAt.continuousWithinAt
    (fun t ht => signedRadialProfile_hasDerivAt f n t (lt_of_le_of_lt hx ht))
    hi.neg (signedRadialProfile_tendsto_zero f n)
  simpa only [neg_neg, rightPrimitive] using h

-- Right-sided primitives depend only on the positive half-line.
theorem rightPrimitive_congr_nonneg (g h : ℝ → ℝ)
    (he : ∀ x : ℝ, 0 ≤ x → g x = h x) (x : ℝ) (hx : 0 ≤ x) :
    rightPrimitive g x = rightPrimitive h x := by
  unfold rightPrimitive
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact he t (le_trans hx ht.le)

theorem rightPrimitive_iterate_congr_nonneg (g h : ℝ → ℝ)
    (he : ∀ x : ℝ, 0 ≤ x → g x = h x) (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (rightPrimitive^[m]) g x = (rightPrimitive^[m]) h x := by
  induction m generalizing x with
  | zero => exact he x hx
  | succ m ih =>
    rw [Function.iterate_succ_apply' , Function.iterate_succ_apply']
    exact rightPrimitive_congr_nonneg _ _ ih x hx

theorem actual_integer_radial_inversion (f : EvenSchwartzProfile) (m : ℕ)
    (x : ℝ) (hx : 0 ≤ x) :
    (rightPrimitive^[m]) (signedRadialProfile f m) x = f.1 (Real.sqrt x) := by
  induction m generalizing x with
  | zero => simp [signedRadialProfile, evenRadialIterate]
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact (rightPrimitive_iterate_congr_nonneg _ _
      (signedRadialProfile_primitive f m) m x hx).trans (ih x hx)

-- Actual tail integrability at translated nonnegative arguments.
theorem signedRadialProfile_translated_tail (f : EvenSchwartzProfile) (n : ℕ)
    (x : ℝ) (hx : 0 ≤ x) :
    IntegrableOn (fun u : ℝ => signedRadialProfile f n (x+u)) (Ioi (0:ℝ)) := by
  have hi : IntegrableOn (signedRadialProfile f n) (Ioi x) :=
    (signedRadialProfile_integrable f n).mono_set (fun t ht => lt_of_le_of_lt hx ht)
  have hg : Integrable ((Ioi x).indicator (signedRadialProfile f n)) :=
    (integrable_indicator_iff measurableSet_Ioi).2 hi
  have ht : Integrable (fun u : ℝ => (Ioi x).indicator (signedRadialProfile f n) (x+u)) :=
    hg.comp_add_left x
  apply ht.integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hh : x+u ∈ Ioi x := by
    have hu' : 0 < u := hu
    change x < x+u
    linarith
  rw [Set.indicator_of_mem hh]

theorem actual_abel_square (f : EvenSchwartzProfile) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    rightAbel (rightAbel (signedRadialProfile f (n+1))) x = signedRadialProfile f n x := by
  rw [rightAbel_square_of_tail _ _ (signedRadialProfile_continuous f (n+1))
    (signedRadialProfile_translated_tail f (n+1) x hx)]
  exact signedRadialProfile_primitive f n x hx

theorem actual_half_integer_radial_inversion (f : EvenSchwartzProfile) (m : ℕ)
    (x : ℝ) (hx : 0 ≤ x) :
    (rightPrimitive^[m]) (rightAbel (rightAbel (signedRadialProfile f (m+1)))) x =
      f.1 (Real.sqrt x) := by
  exact (rightPrimitive_iterate_congr_nonneg _ _ (actual_abel_square f m) m x hx).trans
    (actual_integer_radial_inversion f m x hx)

#print axioms signedRadialProfile_continuous
#print axioms signedRadialProfile_integrable
#print axioms signedRadialProfile_hasDerivAt
#print axioms signedRadialProfile_tendsto_zero
#print axioms signedRadialProfile_primitive
#print axioms rightPrimitive_congr_nonneg
#print axioms rightPrimitive_iterate_congr_nonneg
#print axioms actual_integer_radial_inversion
#print axioms signedRadialProfile_translated_tail
#print axioms actual_abel_square
#print axioms actual_half_integer_radial_inversion
end ActualHalfLineInversion


section SpectralMarginalBridge
open MeasureTheory Set
open scoped BigOperators SchwartzMap

-- Normalized one-coordinate radial marginal on squared-radius profiles.
noncomputable def radialMarginal (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t : ℝ, g (x+t^2)) / Real.sqrt Real.pi

theorem radialMarginal_eq_abel (g : ℝ → ℝ) (x : ℝ) :
    radialMarginal g x = rightAbel g x := by
  unfold radialMarginal
  rw [rightAbel_quadrature]
  have he : ∀ t : ℝ, g (x+|t|^2) = g (x+t^2) := by
    intro t
    rw [sq_abs]
  rw [even_integral_twice (fun t : ℝ => g (x+t^2)) (by
    intro t
    exact he t)]
  ring

theorem radialMarginal_congr_nonneg (g h : ℝ → ℝ)
    (he : ∀ x : ℝ, 0 ≤ x → g x = h x) (x : ℝ) (hx : 0 ≤ x) :
    radialMarginal g x = radialMarginal h x := by
  unfold radialMarginal
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  exact he _ (add_nonneg hx (sq_nonneg t))

theorem radialMarginal_iterate_congr_nonneg (g h : ℝ → ℝ)
    (he : ∀ x : ℝ, 0 ≤ x → g x = h x) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (radialMarginal^[n]) g x = (radialMarginal^[n]) h x := by
  induction n generalizing x with
  | zero => exact he x hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact radialMarginal_congr_nonneg _ _ ih x hx

theorem actual_two_coordinate_marginal (f : EvenSchwartzProfile) (n : ℕ)
    (x : ℝ) (hx : 0 ≤ x) :
    radialMarginal (radialMarginal (signedRadialProfile f (n+1))) x =
      signedRadialProfile f n x := by
  have he : radialMarginal = rightAbel := by
    funext g x
    exact radialMarginal_eq_abel g x
  rw [he]
  exact actual_abel_square f n x hx

-- Actual repeated coordinate marginal, with no postulated marginal recurrence.
theorem actual_odd_dimension_marginal (f : EvenSchwartzProfile) (m : ℕ)
    (x : ℝ) (hx : 0 ≤ x) :
    (radialMarginal^[2*m]) (signedRadialProfile f m) x = f.1 (Real.sqrt x) := by
  induction m generalizing x with
  | zero => simp [signedRadialProfile, evenRadialIterate]
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+2 by omega, Function.iterate_add_apply]
    apply Eq.trans _ (ih x hx)
    apply radialMarginal_iterate_congr_nonneg
    intro y hy
    rw [Function.iterate_succ_apply, Function.iterate_one]
    exact actual_two_coordinate_marginal f m y hy
    exact hx

theorem actual_even_dimension_marginal (f : EvenSchwartzProfile) (m : ℕ)
    (x : ℝ) (hx : 0 ≤ x) :
    (radialMarginal^[2*m+1]) (rightAbel (signedRadialProfile f (m+1))) x =
      f.1 (Real.sqrt x) := by
  rw [Function.iterate_succ_apply]
  apply Eq.trans _ (actual_odd_dimension_marginal f m x hx)
  apply radialMarginal_iterate_congr_nonneg
  intro y hy
  rw [radialMarginal_eq_abel]
  exact actual_abel_square f m y hy
  exact hx

-- Real quadratic-form definition on an arbitrary finite configuration.
def realPositiveKernel {X : Type*} (K : X → X → ℝ) : Prop :=
  ∀ (n : ℕ) (p : Fin n → X) (a : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, a i * a j * K (p i) (p j)

-- Pullback along any map; dimensional nesting follows for isometric embeddings.
theorem realPositiveKernel_pullback {X Y : Type*} (K : Y → Y → ℝ)
    (hK : realPositiveKernel K) (e : X → Y) :
    realPositiveKernel (fun x y => K (e x) (e y)) := by
  intro n p a
  exact hK n (e ∘ p) a

-- Pointwise cosine Gram identity, independent of measure or dimension.
theorem cosine_gram_nonneg {n : ℕ} (a t : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * Real.cos (t i - t j) := by
  have he : (∑ i, ∑ j, a i*a j*Real.cos (t i-t j)) =
      (∑ i, a i*Real.cos (t i))^2 + (∑ i, a i*Real.sin (t i))^2 := by
    simp only [Real.cos_sub, mul_add, Finset.sum_add_distrib, pow_two,
      Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
      apply Finset.sum_congr rfl <;> intro j hj <;> ring
  rw [he]
  positivity

-- Actual integral positivity from a nonnegative spectral density.
-- Integrability of the individual cosine integrands is explicit here.
theorem cosine_integral_positive {X Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Ω → ℝ) (phase : X → Ω → ℝ)
    (hs : ∀ w, 0 ≤ s w)
    (hi : ∀ x y, Integrable (fun w => s w * Real.cos (phase x w-phase y w)) μ) :
    realPositiveKernel (fun x y => ∫ w, s w * Real.cos (phase x w-phase y w) ∂μ) := by
  classical
  intro n p a
  have hterm : ∀ i j : Fin n, Integrable
      (fun w => a i*a j*(s w*Real.cos (phase (p i) w-phase (p j) w))) μ :=
    fun i j => (hi (p i) (p j)).const_mul _
  have hrow : ∀ i : Fin n, Integrable
      (fun w => ∑ j, a i*a j*(s w*Real.cos (phase (p i) w-phase (p j) w))) μ := by
    intro i
    exact integrable_finset_sum _ (fun j _ => hterm i j)
  have he : (∑ i, ∑ j, a i*a j*(∫ w, s w*Real.cos (phase (p i) w-phase (p j) w) ∂μ)) =
      ∫ w, ∑ i, ∑ j, a i*a j*(s w*Real.cos (phase (p i) w-phase (p j) w)) ∂μ := by
    rw [integral_finset_sum _ (fun i _ => hrow i)]
    apply Finset.sum_congr rfl
    intro i hi'
    rw [integral_finset_sum _ (fun j _ => hterm i j)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_const_mul]
  rw [he]
  apply integral_nonneg
  intro w
  have h := cosine_gram_nonneg a (fun i => phase (p i) w)
  have hfactor : (∑ i, ∑ j, a i*a j*(s w*Real.cos (phase (p i) w-phase (p j) w))) =
      s w * (∑ i, ∑ j, a i*a j*Real.cos (phase (p i) w-phase (p j) w)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi'
    apply Finset.sum_congr rfl
    intro j hj
    ring
  change 0 ≤ ∑ i, ∑ j, a i*a j*(s w*Real.cos (phase (p i) w-phase (p j) w))
  rw [hfactor]
  exact mul_nonneg (hs w) h

#print axioms radialMarginal_eq_abel
#print axioms radialMarginal_congr_nonneg
#print axioms radialMarginal_iterate_congr_nonneg
#print axioms actual_two_coordinate_marginal
#print axioms actual_odd_dimension_marginal
#print axioms actual_even_dimension_marginal
#print axioms realPositiveKernel_pullback
#print axioms cosine_gram_nonneg
#print axioms cosine_integral_positive
end SpectralMarginalBridge


section SpectralConsequences
open MeasureTheory Set
open scoped BigOperators SchwartzMap

-- Actual 1D characteristic function of the even Schwartz density.
noncomputable def radialCharacteristic (f : EvenSchwartzProfile) (r : ℝ) : ℝ :=
  ∫ t : ℝ, f.1 t * Real.cos (r*t)

-- Integrability of the cosine transform follows from the density, not
-- from an independent assumption on each frequency.
theorem radialCharacteristic_integrable (f : EvenSchwartzProfile) (r : ℝ) :
    Integrable (fun t : ℝ => f.1 t * Real.cos (r*t)) := by
  apply f.1.integrable.norm.mono'
  · exact (f.1.continuous.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable
  · filter_upwards [] with t
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

theorem radialCharacteristic_even (f : EvenSchwartzProfile) (r : ℝ) :
    radialCharacteristic f (-r) = radialCharacteristic f r := by
  unfold radialCharacteristic
  apply integral_congr_ae
  filter_upwards [] with t
  rw [neg_mul, Real.cos_neg]

theorem radialCharacteristic_abs (f : EvenSchwartzProfile) (r : ℝ) :
    radialCharacteristic f |r| = radialCharacteristic f r := by
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_neg hr, radialCharacteristic_even]

-- Unconditional D1 admission for any nonnegative even Schwartz density.
theorem radialCharacteristic_positive_line (f : EvenSchwartzProfile)
    (hf : ∀ t : ℝ, 0 ≤ f.1 t) :
    realPositiveKernel (fun x y : ℝ => radialCharacteristic f |x-y|) := by
  have h := cosine_integral_positive (X := ℝ) volume
    (fun t : ℝ => f.1 t) (fun x t : ℝ => x*t) hf (by
      intro x y
      have he : (fun t : ℝ => f.1 t * Real.cos (x*t-y*t)) =
          (fun t : ℝ => f.1 t * Real.cos ((x-y)*t)) := by
        funext t
        rw [sub_mul]
      rw [he]
      exact radialCharacteristic_integrable f (x-y))
  have he : (fun x y : ℝ => radialCharacteristic f |x-y|) =
      (fun x y : ℝ => ∫ t : ℝ, f.1 t * Real.cos (x*t-y*t)) := by
    funext x y
    rw [radialCharacteristic_abs]
    unfold radialCharacteristic
    simp only [sub_mul]
  rw [he]
  exact h

-- Concrete squared Euclidean distance avoids silently using the sup norm
-- on Fin d → ℝ. This is exactly the standard finite-dimensional metric.
noncomputable def euclideanDistance (d : ℕ) (x y : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, (x i-y i)^2)

def dimensionAdmissible (K : ℝ → ℝ) (d : ℕ) : Prop :=
  realPositiveKernel (fun x y : Fin d → ℝ => K (euclideanDistance d x y))

-- Zero-padding is an isometric inclusion, proved by a finite sum identity.
-- General monotonicity is expressed through any proved isometric embedding.
theorem dimensionAdmissible_of_isometric_embedding (K : ℝ → ℝ) (d e : ℕ)
    (hK : dimensionAdmissible K e) (ι : (Fin d → ℝ) → (Fin e → ℝ))
    (hι : ∀ x y, euclideanDistance e (ι x) (ι y) = euclideanDistance d x y) :
    dimensionAdmissible K d := by
  have h := realPositiveKernel_pullback _ hK ι
  intro n p a
  have h' := h n p a
  change 0 ≤ ∑ i, ∑ j, a i*a j*K (euclideanDistance e (ι (p i)) (ι (p j))) at h'
  simp only [hι] at h'
  exact h'

-- D1 with explicit finite-coordinate Euclidean metric.
theorem radialCharacteristic_admissible_one (f : EvenSchwartzProfile)
    (hf : ∀ t : ℝ, 0 ≤ f.1 t) :
    dimensionAdmissible (radialCharacteristic f) 1 := by
  have h := realPositiveKernel_pullback _ (radialCharacteristic_positive_line f hf)
    (fun x : Fin 1 → ℝ => x 0)
  intro n p a
  have h' := h n p a
  change 0 ≤ ∑ i, ∑ j, a i*a j*radialCharacteristic f |p i 0-p j 0| at h'
  simpa only [euclideanDistance, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] using h'

-- For any candidate profile, the repeated marginal sign is inherited.
theorem radialMarginal_nonneg (g : ℝ → ℝ)
    (hg : ∀ x ≥ 0, 0 ≤ g x) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ radialMarginal g x := by
  unfold radialMarginal
  apply div_nonneg
  · apply integral_nonneg
    intro t
    exact hg _ (add_nonneg hx (sq_nonneg t))
  · exact Real.sqrt_nonneg _

theorem radialMarginal_iterate_nonneg (g : ℝ → ℝ)
    (hg : ∀ x ≥ 0, 0 ≤ g x) (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (radialMarginal^[m]) g x := by
  induction m generalizing x with
  | zero => exact hg x hx
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact radialMarginal_nonneg _ ih x hx

-- The actual odd and even candidate spectra, with their positive
-- normalization separated from the sign test.
noncomputable def oddSpectrumProfile (f : EvenSchwartzProfile) (m : ℕ) : ℝ → ℝ :=
  signedRadialProfile f m

noncomputable def evenSpectrumProfile (f : EvenSchwartzProfile) (m : ℕ) : ℝ → ℝ :=
  rightAbel (signedRadialProfile f (m+1))

theorem odd_spectral_admission_implies_density_nonneg
    (f : EvenSchwartzProfile) (m : ℕ)
    (hs : ∀ x ≥ 0, 0 ≤ oddSpectrumProfile f m x) (t : ℝ) :
    0 ≤ f.1 t := by
  have h := radialMarginal_iterate_nonneg _ hs (2*m) (t^2) (sq_nonneg t)
  rw [oddSpectrumProfile, actual_odd_dimension_marginal f m (t^2) (sq_nonneg t),
    Real.sqrt_sq_eq_abs] at h
  rcases le_or_gt 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using h
  · simpa only [abs_of_neg ht, f.2 t] using h

theorem even_spectral_admission_implies_density_nonneg
    (f : EvenSchwartzProfile) (m : ℕ)
    (hs : ∀ x ≥ 0, 0 ≤ evenSpectrumProfile f m x) (t : ℝ) :
    0 ≤ f.1 t := by
  have h := radialMarginal_iterate_nonneg _ hs (2*m+1) (t^2) (sq_nonneg t)
  rw [evenSpectrumProfile, actual_even_dimension_marginal f m (t^2) (sq_nonneg t),
    Real.sqrt_sq_eq_abs] at h
  rcases le_or_gt 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using h
  · simpa only [abs_of_neg ht, f.2 t] using h

#print axioms radialCharacteristic_integrable
#print axioms radialCharacteristic_even
#print axioms radialCharacteristic_abs
#print axioms radialCharacteristic_positive_line
#print axioms dimensionAdmissible_of_isometric_embedding
#print axioms radialCharacteristic_admissible_one
#print axioms radialMarginal_nonneg
#print axioms radialMarginal_iterate_nonneg
#print axioms odd_spectral_admission_implies_density_nonneg
#print axioms even_spectral_admission_implies_density_nonneg
-- d-dimensional sufficiency (the easy Bochner direction) for the actual
-- Euclidean metric on Fin d → ℝ. `hK` only says that g is a spectral density
-- of K (cosine-transform representation); it assumes nothing about the sign
-- of K or of any quadratic form. Necessity (admissible → density ≥ 0) is NOT
-- proved here and remains the open half of the Paper IX equivalence.
theorem spectralDensity_nonneg_implies_admissible (K : ℝ → ℝ) (d : ℕ)
    (g : (Fin d → ℝ) → ℝ) (hg : ∀ ξ, 0 ≤ g ξ) (hint : Integrable g)
    (hK : ∀ x y : Fin d → ℝ, K (euclideanDistance d x y) =
      ∫ ξ, g ξ * Real.cos (∑ i, (x i - y i) * ξ i)) :
    dimensionAdmissible K d := by
  have hcont : ∀ x y : Fin d → ℝ, Continuous
      (fun ξ : Fin d → ℝ => Real.cos (∑ i, x i * ξ i - ∑ i, y i * ξ i)) := by
    intro x y
    exact Real.continuous_cos.comp
      ((continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)).sub
        (continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)))
  have h := cosine_integral_positive (X := Fin d → ℝ) volume g
    (fun x ξ => ∑ i, x i * ξ i) hg (by
      intro x y
      apply hint.norm.mono'
      · exact hint.aestronglyMeasurable.mul (hcont x y).aestronglyMeasurable
      · filter_upwards [] with ξ
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (by
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩))
  intro n p a
  have he : ∀ i j : Fin n, K (euclideanDistance d (p i) (p j)) =
      ∫ ξ, g ξ * Real.cos (∑ k, p i k * ξ k - ∑ k, p j k * ξ k) := by
    intro i j
    rw [hK]
    apply integral_congr_ae
    filter_upwards [] with ξ
    simp only [sub_mul, Finset.sum_sub_distrib]
  change 0 ≤ ∑ i, ∑ j, a i * a j * K (euclideanDistance d (p i) (p j))
  simp only [he]
  exact h n p a

-- Radial form: the spectral density depends only on |ξ|.
theorem radialSpectralDensity_nonneg_implies_admissible (K : ℝ → ℝ) (d : ℕ)
    (G : ℝ → ℝ) (hG : ∀ r ≥ 0, 0 ≤ G r)
    (hint : Integrable (fun ξ : Fin d → ℝ => G (euclideanDistance d ξ 0)))
    (hK : ∀ x y : Fin d → ℝ, K (euclideanDistance d x y) =
      ∫ ξ, G (euclideanDistance d ξ 0) * Real.cos (∑ i, (x i - y i) * ξ i)) :
    dimensionAdmissible K d :=
  spectralDensity_nonneg_implies_admissible K d _
    (fun ξ => hG _ (by unfold euclideanDistance; exact Real.sqrt_nonneg _)) hint hK

#print axioms spectralDensity_nonneg_implies_admissible
#print axioms radialSpectralDensity_nonneg_implies_admissible
end SpectralConsequences


section ProductSpectralBridge
open MeasureTheory Set
open scoped BigOperators SchwartzMap

-- Explicit zero padding, not an assumed isometric embedding.
theorem euclideanDistance_zero_cons (d : ℕ) (x y : Fin d → ℝ) :
    euclideanDistance (d+1) (Fin.cons 0 x) (Fin.cons 0 y) =
      euclideanDistance d x y := by
  simp only [euclideanDistance, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add]

theorem dimensionAdmissible_pred (K : ℝ → ℝ) (d : ℕ)
    (h : dimensionAdmissible K (d+1)) : dimensionAdmissible K d :=
  dimensionAdmissible_of_isometric_embedding K d (d+1) h
    (fun x : Fin d → ℝ => Fin.cons 0 x) (euclideanDistance_zero_cons d)

theorem dimensionAdmissible_antitone (K : ℝ → ℝ) {d e : ℕ}
    (hde : d ≤ e) (h : dimensionAdmissible K e) :
    dimensionAdmissible K d := by
  induction hde with
  | refl => exact h
  | step hle ih => exact ih (dimensionAdmissible_pred K _ h)

-- Genuine finite-product integral, rather than the iterated marginal.
noncomputable def productRadialIntegral (g : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (∫ w : Fin n → ℝ, g (x + ∑ i, (w i)^2)) / (Real.sqrt Real.pi)^n

-- Fubini on the actual coordinate product. Integrability of the full
-- lift is explicit; it will subsequently be derived from profile decay.
theorem productRadialIntegral_succ (g : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hi : Integrable (fun w : Fin (n+1) → ℝ => g (x + ∑ i, (w i)^2))) :
    productRadialIntegral g (n+1) x =
      radialMarginal (productRadialIntegral g n) x := by
  let μ : Fin (n+1) → Measure ℝ := fun _ => volume
  let E := (measurePreserving_piFinSuccAbove μ 0).symm
  let F : (Fin (n+1) → ℝ) → ℝ := fun w => g (x + ∑ i, (w i)^2)
  have hprod : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      g (x+p.1^2+∑ i, (p.2 i)^2)) (volume.prod volume) := by
    have hh := (E.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hi
    change Integrable (F ∘ _) _ at hh
    simpa [μ, MeasureTheory.volume_pi, F, E, Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.sum_univ_succ, Fin.insertNth_zero,
      Fin.zero_succAbove, add_assoc] using hh
  have he : (∫ w : Fin (n+1) → ℝ, F w) =
      ∫ p : ℝ × (Fin n → ℝ), g (x+p.1^2+∑ i, (p.2 i)^2) ∂(volume.prod volume) := by
    have hE := E.integral_comp' F
    simp [μ, MeasureTheory.volume_pi, F, E, Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.sum_univ_succ, Fin.insertNth_zero, Fin.zero_succAbove, add_assoc] at hE ⊢
    exact hE.symm
  unfold productRadialIntegral radialMarginal
  change (∫ w : Fin (n+1) → ℝ, F w) / (Real.sqrt Real.pi)^(n+1) =
    (∫ t : ℝ, (∫ w : Fin n → ℝ, g (x+t^2+∑ i, (w i)^2)) /
      (Real.sqrt Real.pi)^n) / Real.sqrt Real.pi
  rw [he, integral_prod _ hprod, integral_div, pow_succ]
  ring

-- Axis Fourier slice for a genuine product spectrum, with the
-- product integrability assumption stated exactly.
theorem product_cosine_axis_slice (g : ℝ → ℝ) (n : ℕ) (r : ℝ)
    (hi : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      g (p.1^2 + ∑ i, (p.2 i)^2) * Real.cos (r*p.1))
      (volume.prod volume)) :
    (∫ p : ℝ × (Fin n → ℝ),
       g (p.1^2 + ∑ i, (p.2 i)^2) * Real.cos (r*p.1) ∂(volume.prod volume)) /
      (Real.sqrt Real.pi)^n =
    ∫ t : ℝ, productRadialIntegral g n (t^2) * Real.cos (r*t) := by
  rw [integral_prod _ hi]
  unfold productRadialIntegral
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [integral_mul_const]
  ring

-- Explicit axis slice equality once the genuine product marginal is known.
theorem product_cosine_axis_representation (f : EvenSchwartzProfile)
    (g : ℝ → ℝ) (n : ℕ) (r : ℝ)
    (hm : ∀ t : ℝ, productRadialIntegral g n (t^2) = f.1 t)
    (hi : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      g (p.1^2 + ∑ i, (p.2 i)^2) * Real.cos (r*p.1))
      (volume.prod volume)) :
    (∫ p : ℝ × (Fin n → ℝ),
       g (p.1^2 + ∑ i, (p.2 i)^2) * Real.cos (r*p.1) ∂(volume.prod volume)) /
      (Real.sqrt Real.pi)^n = radialCharacteristic f r := by
  rw [product_cosine_axis_slice g n r hi]
  unfold radialCharacteristic
  simp only [hm]

#print axioms euclideanDistance_zero_cons
#print axioms dimensionAdmissible_pred
#print axioms dimensionAdmissible_antitone
#print axioms productRadialIntegral_succ
#print axioms product_cosine_axis_slice
#print axioms product_cosine_axis_representation
end ProductSpectralBridge


section SpectralNecessity
open MeasureTheory
open scoped BigOperators

-- The signed spectrum must pass every finite squared exponential-sum test.
-- The sign of s is unrestricted. No Bochner representation measure is assumed.
theorem signedSpectrum_finite_square_test {X Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Ω → ℝ) (phase : X → Ω → ℝ)
    (hi : ∀ x y, Integrable (fun w => s w * Real.cos (phase x w-phase y w)) μ)
    (hK : realPositiveKernel (fun x y => ∫ w, s w * Real.cos (phase x w-phase y w) ∂μ))
    {n : ℕ} (p : Fin n → X) (a : Fin n → ℝ) :
    0 ≤ ∫ w, s w * ((∑ i, a i * Real.cos (phase (p i) w))^2 +
      (∑ i, a i * Real.sin (phase (p i) w))^2) ∂μ := by
  classical
  have hterm : ∀ i j : Fin n, Integrable
      (fun w => a i*a j*(s w*Real.cos (phase (p i) w-phase (p j) w))) μ :=
    fun i j => (hi (p i) (p j)).const_mul _
  have hrow : ∀ i : Fin n, Integrable
      (fun w => ∑ j, a i*a j*(s w*Real.cos (phase (p i) w-phase (p j) w))) μ := by
    intro i
    exact integrable_finset_sum _ (fun j _ => hterm i j)
  have he : (∑ i, ∑ j, a i*a j*(∫ w, s w*Real.cos (phase (p i) w-phase (p j) w) ∂μ)) =
      ∫ w, ∑ i, ∑ j, a i*a j*(s w*Real.cos (phase (p i) w-phase (p j) w)) ∂μ := by
    rw [integral_finset_sum _ (fun i _ => hrow i)]
    apply Finset.sum_congr rfl
    intro i hi'
    rw [integral_finset_sum _ (fun j _ => hterm i j)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_const_mul]
  have hpos := hK n p a
  change 0 ≤ ∑ i, ∑ j, a i*a j*(∫ w, s w*Real.cos (phase (p i) w-phase (p j) w) ∂μ) at hpos
  rw [he] at hpos
  refine le_of_le_of_eq hpos (integral_congr_ae ?_)
  filter_upwards [] with w
  let t : Fin n → ℝ := fun i => phase (p i) w
  have hgram : (∑ i, ∑ j, a i*a j*Real.cos (t i-t j)) =
      (∑ i, a i*Real.cos (t i))^2 + (∑ i, a i*Real.sin (t i))^2 := by
    simp only [Real.cos_sub, mul_add, Finset.sum_add_distrib, pow_two,
      Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
      apply Finset.sum_congr rfl <;> intro j hj <;> ring
  change (∑ i, ∑ j, a i*a j*(s w*Real.cos (t i-t j))) = _
  rw [← hgram]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms signedSpectrum_finite_square_test
end SpectralNecessity


section LocalizationWitness
open MeasureTheory ProbabilityTheory
open scoped BigOperators

private theorem iid_pair_preserving {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    MeasurePreserving (fun x : Fin n → X => (x i, x j))
      (Measure.pi (fun _ : Fin n => μ)) (μ.prod μ) := by
  let ν := fun _ : Fin n => μ
  have hi : iIndepFun (fun i (x : Fin n → X) => x i) (Measure.pi ν) :=
    iIndepFun_pi (μ := ν) (X := fun _ : Fin n => (id : X → X))
      (fun _ => measurable_id.aemeasurable)
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  rw [(hi.indepFun h).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable,
    (measurePreserving_eval ν i).map_eq, (measurePreserving_eval ν j).map_eq]

theorem iid_gram_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : X × X → ℝ)
    (hd : Integrable (fun x => F (x,x)) μ) (ho : Integrable F (μ.prod μ))
    (n : ℕ) :
    (∫ x : Fin n → X, ∑ i, ∑ j, F (x i, x j) ∂Measure.pi (fun _ : Fin n => μ)) =
    n * ((∫ x, F (x,x) ∂μ) + ((n : ℝ)-1) * ∫ z, F z ∂(μ.prod μ)) := by
  classical
  let ν := fun _ : Fin n => μ
  let D := ∫ x, F (x,x) ∂μ
  let O := ∫ z, F z ∂(μ.prod μ)
  have hh (i j : Fin n) : Integrable (fun x : Fin n → X => F (x i, x j)) (Measure.pi ν) := by
    by_cases h : i = j
    · subst j
      exact (measurePreserving_eval ν i).integrable_comp_of_integrable hd
    · exact (iid_pair_preserving μ i j h).integrable_comp_of_integrable ho
  have he (i j : Fin n) :
      (∫ x : Fin n → X, F (x i,x j) ∂Measure.pi ν) =
        O + (if j = i then D-O else 0) := by
    by_cases h : i = j
    · subst j
      simp only [if_pos rfl]
      rw [integral_comp_eval (μ := ν) (i := i) (f := fun x => F (x,x)) hd.aestronglyMeasurable]
      dsimp [D, O, ν]
      ring
    · rw [if_neg (Ne.symm h), add_zero]
      have hp := iid_pair_preserving μ i j h
      change _ = ∫ z, F z ∂(μ.prod μ)
      rw [← hp.map_eq]
      exact (integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ ho.aestronglyMeasurable)).symm
  change (∫ x : Fin n → X, ∑ i, ∑ j, F (x i, x j) ∂Measure.pi ν) = _
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hh i j))]
  simp_rw [integral_finset_sum _ (fun j _ => hh _ j), he, Finset.sum_add_distrib]
  simp [D, O, ν, nsmul_eq_mul] <;> ring

-- F is the signed coefficient-weighted Gram entry. Negativity of the pair
-- integral with the finite diagonal correction forces an actual configuration.
theorem exists_negative_gram_of_pair_average {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X → X → ℝ) (a : X → ℝ)
    (hd : Integrable (fun x => a x*a x*K x x) μ)
    (ho : Integrable (fun z : X × X => a z.1*a z.2*K z.1 z.2) (μ.prod μ))
    (n : ℕ) (hn : 0 < n)
    (hneg : (∫ x, a x*a x*K x x ∂μ) + ((n : ℝ)-1) *
      (∫ z : X × X, a z.1*a z.2*K z.1 z.2 ∂(μ.prod μ)) < 0) :
    ∃ p : Fin n → X, (∑ i, ∑ j, a (p i)*a (p j)*K (p i) (p j)) < 0 := by
  by_contra! h
  have hpos : 0 ≤ ∫ p : Fin n → X, ∑ i, ∑ j, a (p i)*a (p j)*K (p i) (p j)
      ∂Measure.pi (fun _ : Fin n => μ) := integral_nonneg (fun p => h p)
  have he := iid_gram_integral μ (fun z : X × X => a z.1*a z.2*K z.1 z.2) hd ho n
  exact (not_lt_of_ge hpos) (he.trans_lt (mul_neg_of_pos_of_neg (by exact_mod_cast hn) hneg))

#print axioms iid_gram_integral
#print axioms exists_negative_gram_of_pair_average

theorem localized_cosine_pair_integral {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure W) [SFinite ν]
    (a : X → ℝ) (g : W → ℝ) (t : X → W → ℝ)
    (hc : ∀ w, Integrable (fun x => a x * Real.cos (t x w)) μ)
    (hs : ∀ w, Integrable (fun x => a x * Real.sin (t x w)) μ)
    (hi : Integrable (fun q : (X × X) × W => a q.1.1 * a q.1.2 *
      (g q.2 * Real.cos (t q.1.1 q.2 - t q.1.2 q.2))) ((μ.prod μ).prod ν)) :
    (∫ z : X × X, a z.1 * a z.2 *
      (∫ w, g w * Real.cos (t z.1 w - t z.2 w) ∂ν) ∂(μ.prod μ)) =
    ∫ w, g w * ((∫ x, a x * Real.cos (t x w) ∂μ)^2 +
      (∫ x, a x * Real.sin (t x w) ∂μ)^2) ∂ν := by
  have pull (z : X × X) := integral_const_mul (μ := ν) (a z.1 * a z.2) (fun w => g w * Real.cos (t z.1 w - t z.2 w))
  simp_rw [← pull]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [] with w
  let C := fun x => a x * Real.cos (t x w)
  let S := fun x => a x * Real.sin (t x w)
  have H : (fun z : X × X => a z.1 * a z.2 * (g w * Real.cos (t z.1 w - t z.2 w))) =
      fun z => g w * (C z.1 * C z.2 + S z.1 * S z.2) := by
    funext z
    simp only [C, S, Real.cos_sub]
    ring
  rw [H, integral_const_mul, integral_add ((hc w).mul_prod (hc w)) ((hs w).mul_prod (hs w)),
      integral_prod_mul (μ := μ) (ν := μ) C C, integral_prod_mul (μ := μ) (ν := μ) S S]
  simp only [C, S, pow_two]

#print axioms localized_cosine_pair_integral


theorem pair_average_nonneg_of_realPositiveKernel {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X → X → ℝ) (a : X → ℝ)
    (hK : realPositiveKernel K)
    (hd : Integrable (fun x => a x*a x*K x x) μ)
    (ho : Integrable (fun z : X × X => a z.1*a z.2*K z.1 z.2) (μ.prod μ)) :
    0 ≤ ∫ z : X × X, a z.1*a z.2*K z.1 z.2 ∂(μ.prod μ) := by
  let O := ∫ z : X × X, a z.1*a z.2*K z.1 z.2 ∂(μ.prod μ)
  let D := ∫ x, a x*a x*K x x ∂μ
  change 0 ≤ O
  by_contra! h
  obtain ⟨k, hk⟩ := exists_nat_gt (D / (-O))
  have hbound := (div_lt_iff₀ (neg_pos.mpr h)).mp hk
  have hneg : D + (((k+1 : ℕ) : ℝ)-1)*O < 0 := by
    push_cast
    nlinarith
  obtain ⟨p, hp⟩ := exists_negative_gram_of_pair_average μ K a hd ho (k+1) (by omega) hneg
  exact (not_lt_of_ge (hK (k+1) p (fun i => a (p i)))) hp

#print axioms pair_average_nonneg_of_realPositiveKernel

theorem exists_negative_gram_of_localized_cosine {X W : Type*} [MeasurableSpace X]
    [MeasurableSpace W] (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure W) [SFinite ν]
    (a : X → ℝ) (g : W → ℝ) (t : X → W → ℝ)
    (hc : ∀ w, Integrable (fun x => a x * Real.cos (t x w)) μ)
    (hs : ∀ w, Integrable (fun x => a x * Real.sin (t x w)) μ)
    (hi : Integrable (fun q : (X × X) × W => a q.1.1 * a q.1.2 *
      (g q.2 * Real.cos (t q.1.1 q.2 - t q.1.2 q.2))) ((μ.prod μ).prod ν))
    (hd : Integrable (fun x => a x*a x*(∫ w, g w ∂ν)) μ)
    (hneg : (∫ w, g w * ((∫ x, a x * Real.cos (t x w) ∂μ)^2 +
      (∫ x, a x * Real.sin (t x w) ∂μ)^2) ∂ν) < 0) :
    ∃ (n : ℕ) (p : Fin n → X), (∑ i, ∑ j, a (p i)*a (p j)*
      (∫ w, g w * Real.cos (t (p i) w - t (p j) w) ∂ν)) < 0 := by
  let K := fun x y => ∫ w, g w * Real.cos (t x w - t y w) ∂ν
  have hd' : Integrable (fun x => a x*a x*K x x) μ := by simpa [K] using hd
  have ho : Integrable (fun z : X × X => a z.1*a z.2*K z.1 z.2) (μ.prod μ) := by
    have h := hi.integral_prod_left
    simpa only [K, integral_const_mul] using h
  have H := (localized_cosine_pair_integral μ ν a g t hc hs hi).trans_lt hneg
  let O := ∫ z : X × X, a z.1*a z.2*K z.1 z.2 ∂(μ.prod μ)
  let D := ∫ x, a x*a x*K x x ∂μ
  have hO : O < 0 := H
  obtain ⟨k, hk⟩ := exists_nat_gt (D / (-O))
  have hbound := (div_lt_iff₀ (neg_pos.mpr hO)).mp hk
  have hneg' : D + (((k+1 : ℕ) : ℝ)-1)*O < 0 := by
    push_cast
    nlinarith
  exact ⟨k+1, exists_negative_gram_of_pair_average μ K a hd' ho (k+1) (by omega) hneg'⟩

#print axioms exists_negative_gram_of_localized_cosine

end LocalizationWitness


section NecessityGaussianLimit
open MeasureTheory Filter Complex Module
open scoped Topology

-- Necessity, final step (lap 1). If every Gaussian average of g centred at v
-- is nonnegative, then g v ≥ 0. Uses Mathlib's Gaussian approximate identity
-- (Real.tendsto_integral_gaussian_smul'). Only integrability and continuity
-- at v are assumed. The remaining steps (finite PD ⇒ Gaussian averages ≥ 0)
-- are NOT proved here.
theorem nonneg_of_gaussian_averages_nonneg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (g : V → ℝ) (hg : Integrable g) (v : V) (hc : ContinuousAt g v)
    (hpos : ∀ c : ℝ, 0 < c → 0 ≤ ∫ w : V, (Real.pi * c) ^ ((finrank ℝ V : ℝ) / 2) *
      Real.exp (-Real.pi ^ 2 * c * ‖v - w‖ ^ 2) * g w) :
    0 ≤ g v := by
  have T := Real.tendsto_integral_gaussian_smul' (f := fun w => (g w : ℂ)) hg.ofReal
    (Complex.continuous_ofReal.continuousAt.comp hc)
  have T2 := (Complex.continuous_re.tendsto _).comp T
  simp only [Function.comp_def, Complex.ofReal_re] at T2
  apply ge_of_tendsto T2
  filter_upwards [Filter.eventually_gt_atTop 0] with c hc0
  have hpt : (fun w : V => ((Real.pi * c : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
      cexp (-Real.pi ^ 2 * c * ‖v - w‖ ^ 2)) • (g w : ℂ)) =
      fun w : V => (((Real.pi * c) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-Real.pi ^ 2 * c * ‖v - w‖ ^ 2) * g w : ℝ) : ℂ) := by
    funext w
    rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
    first | (push_cast; ring) | push_cast | simp
  convert hpos c hc0 using 1
  rw [hpt]
  first | rw [integral_complex_ofReal, Complex.ofReal_re]
        | rw [integral_ofReal, Complex.ofReal_re]

#print axioms nonneg_of_gaussian_averages_nonneg
end NecessityGaussianLimit

section GaussianWitness
open MeasureTheory ProbabilityTheory Filter Complex Module
open scoped Topology BigOperators
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

private theorem gaussian_squares (u : V) :
    (∫ x : V, Real.cos (inner ℝ x u) ∂stdGaussian V)^2 +
    (∫ x : V, Real.sin (inner ℝ x u) ∂stdGaussian V)^2 =
    Real.exp (-‖u‖^2) := by
  let f := fun x : V => Complex.exp (((inner ℝ x u : ℝ) : ℂ)*Complex.I)
  have hi : Integrable f (stdGaussian V) := by
    refine (integrable_const (1 : ℝ)).mono' (by dsimp [f]; fun_prop) ?_
    filter_upwards [] with x
    simp [f, Complex.norm_exp]
  have h := charFun_stdGaussian u
  change (∫ x, f x ∂stdGaussian V) = _ at h
  have hr := congrArg Complex.re h
  have hs := congrArg Complex.im h
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hi] at hr
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hi] at hs
  simp [f, Complex.reCLM_apply, Complex.exp_re] at hr
  simp [f, Complex.imCLM_apply, Complex.exp_im] at hs
  rw [← Complex.ofReal_pow] at hr hs
  simp only [Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_div, Real.cos_zero,
    Real.sin_zero, mul_one, mul_zero] at hr hs
  rw [hr, hs]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem cos_modulated_positive {X : Type*} (K : X → X → ℝ)
    (hK : realPositiveKernel K) (s : X → ℝ) :
    realPositiveKernel (fun x y => K x y * Real.cos (s x-s y)) := by
  intro n p a
  have hc := hK n p (fun i => a i * Real.cos (s (p i)))
  have hs := hK n p (fun i => a i * Real.sin (s (p i)))
  apply le_of_le_of_eq (add_nonneg hc hs)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [Real.cos_sub]
  ring

private theorem shifted_cosine (g : V → ℝ) (hg : Integrable g)
    (he : ∀ w, g (-w) = g w) (u v : V) :
    (∫ w, g w * Real.cos (inner ℝ u (w-v))) =
      (∫ w, g w * Real.cos (inner ℝ u w)) * Real.cos (inner ℝ u v) := by
  let C := fun w : V => g w * Real.cos (inner ℝ u w)
  let S := fun w : V => g w * Real.sin (inner ℝ u w)
  have hC : Integrable C := by
    refine hg.norm.mono' (hg.aestronglyMeasurable.mul (by fun_prop)) ?_
    filter_upwards [] with w
    exact (show ‖g w * _‖ ≤ ‖g w‖ by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _))
  have hS : Integrable S := by
    refine hg.norm.mono' (hg.aestronglyMeasurable.mul (by fun_prop)) ?_
    filter_upwards [] with w
    exact (show ‖g w * _‖ ≤ ‖g w‖ by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _))
  have hn := integral_neg_eq_self S (volume : Measure V)
  have hodd : (fun w => S (-w)) = fun w => -S w := by
    funext w
    simp [S, he, inner_neg_right]
  rw [hodd, integral_neg] at hn
  have hz : (∫ w, S w) = 0 := by linarith
  have eqf : (fun w => g w * Real.cos (inner ℝ u (w-v))) =
      fun w => C w * Real.cos (inner ℝ u v) + S w * Real.sin (inner ℝ u v) := by
    funext w
    rw [inner_sub_right, Real.cos_sub]
    dsimp [C,S]
    ring
  rw [eqf, integral_add (hC.mul_const _) (hS.mul_const _), integral_mul_const,
      integral_mul_const, hz, zero_mul, add_zero]


theorem signed_cosine_pointwise_necessity (g : V → ℝ) (hg : Integrable g)
    (he : ∀ w, g (-w) = g w) (v : V) (hv : ContinuousAt g v)
    (hK : realPositiveKernel (fun x y : V => ∫ w, g w * Real.cos (inner ℝ (x-y) w))) :
    0 ≤ g v := by
  apply nonneg_of_gaussian_averages_nonneg g hg v hv
  intro c hc
  let k := Real.pi * Real.sqrt c
  let μ := stdGaussian V
  let t := fun (x w : V) => inner ℝ (k • x) (w-v)
  let K := fun x y : V => ∫ w, g w * Real.cos (t x w - t y w)
  have hscale := realPositiveKernel_pullback _ hK (fun x : V => k • x)
  have hmod := cos_modulated_positive _ hscale (fun x : V => inner ℝ (k • x) v)
  have hpos : realPositiveKernel K := by
    have hEq : K = fun x y : V =>
        (∫ w, g w * Real.cos (inner ℝ (k • x-k • y) w)) *
          Real.cos (inner ℝ (k • x) v - inner ℝ (k • y) v) := by
      funext x y
      simpa only [K, t, inner_sub_left] using shifted_cosine g hg he (k • x-k • y) v
    rw [hEq]
    exact hmod
  have cI (w : V) : Integrable (fun x => (1:ℝ)*Real.cos (t x w)) μ := by
    refine (integrable_const (μ := μ) (1 : ℝ)).mono' (by dsimp [t]; fun_prop) ?_
    filter_upwards [] with x
    simpa using Real.abs_cos_le_one (t x w)
  have sI (w : V) : Integrable (fun x => (1:ℝ)*Real.sin (t x w)) μ := by
    refine (integrable_const (μ := μ) (1 : ℝ)).mono' (by dsimp [t]; fun_prop) ?_
    filter_upwards [] with x
    simpa using Real.abs_sin_le_one (t x w)
  have hi : Integrable (fun q : (V × V) × V => (1:ℝ)*1*
      (g q.2 * Real.cos (t q.1.1 q.2 - t q.1.2 q.2))) ((μ.prod μ).prod volume) := by
    simp only [one_mul]
    have dom := (integrable_const (μ := μ.prod μ) (1 : ℝ)).mul_prod hg
    simp only [one_mul] at dom
    refine dom.norm.mono' (hg.aestronglyMeasurable.comp_snd.mul (by dsimp [t]; fun_prop)) ?_
    filter_upwards [] with q
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have ho := hi.integral_prod_left
  have hd : Integrable (fun x : V => (1:ℝ)*1*K x x) μ := by
    simpa [K] using (integrable_const (μ := μ) (∫ w, g w))
  have H := pair_average_nonneg_of_realPositiveKernel μ K (fun _ => 1) hpos hd
    (by simpa only [K, one_mul] using ho)
  have E := localized_cosine_pair_integral μ volume (fun _ : V => 1) g t cI sI hi
  change 0 ≤ ∫ z : V × V, 1*1*K z.1 z.2 ∂(μ.prod μ) at H
  rw [show (∫ z : V × V, 1*1*K z.1 z.2 ∂(μ.prod μ)) = _ from E] at H
  have hsq (w : V) : (∫ x, 1 * Real.cos (t x w) ∂μ)^2 +
      (∫ x, 1 * Real.sin (t x w) ∂μ)^2 =
      Real.exp (-Real.pi^2*c*‖v-w‖^2) := by
    have hh := gaussian_squares (k • (w-v))
    simp only [μ, t, one_mul, real_inner_smul_left, real_inner_smul_right] at hh ⊢
    rw [hh]
    congr 1
    have hk : 0 ≤ k := mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk, mul_pow, norm_sub_rev w v]
    dsimp [k]
    rw [mul_pow, Real.sq_sqrt hc.le]
    ring
  simp_rw [hsq] at H
  have hh := mul_nonneg (show 0 ≤ (Real.pi*c)^((finrank ℝ V : ℝ)/2) by positivity) H
  rw [← integral_const_mul] at hh
  refine le_of_le_of_eq hh (integral_congr_ae ?_)
  filter_upwards [] with w
  ring

theorem negative_point_has_finite_gram_witness (g : V → ℝ) (hg : Integrable g)
    (he : ∀ w, g (-w) = g w) (v : V) (hv : ContinuousAt g v) (h : g v < 0) :
    ∃ (n : ℕ) (p : Fin n → V) (a : Fin n → ℝ),
      (∑ i, ∑ j, a i*a j*(∫ w, g w * Real.cos (inner ℝ (p i-p j) w))) < 0 := by
  by_contra! hn
  exact (not_lt_of_ge (signed_cosine_pointwise_necessity g hg he v hv hn)) h

#print axioms signed_cosine_pointwise_necessity
#print axioms negative_point_has_finite_gram_witness

theorem even_cosine_transform_positive_iff (g : V → ℝ) (hg : Integrable g)
    (he : ∀ w, g (-w) = g w) (hc : Continuous g) :
    realPositiveKernel (fun x y : V => ∫ w, g w * Real.cos (inner ℝ (x-y) w)) ↔
      ∀ w, 0 ≤ g w := by
  constructor
  · intro h w
    exact signed_cosine_pointwise_necessity g hg he w hc.continuousAt h
  · intro h
    simp only [inner_sub_left]
    apply cosine_integral_positive volume g (fun x w : V => inner ℝ x w) h
    intro x y
    refine hg.norm.mono' (hg.aestronglyMeasurable.mul (by fun_prop)) ?_
    filter_upwards [] with w
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

#print axioms even_cosine_transform_positive_iff

end GaussianWitness


section PaperIXRepresentation
open MeasureTheory Set Filter
open scoped BigOperators Topology SchwartzMap RealInnerProductSpace
open WithLp

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem radial_cosine_equal_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (g : ℝ → ℝ) (x y : V) (h : ‖x‖ = ‖y‖) :
    (∫ w : V, g (‖w‖^2)*Real.cos (inner ℝ x w)) =
      ∫ w : V, g (‖w‖^2)*Real.cos (inner ℝ y w) := by
  let R : V ≃ₗᵢ[ℝ] V := (ℝ ∙ (x-y))ᗮ.reflection
  have he : R x = y := Submodule.reflection_sub h
  have hh := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    (fun w => g (‖w‖^2)*Real.cos (inner ℝ y w))
  rw [← hh, ← he]
  simp only [R.norm_map, R.inner_map_map]

private theorem split_axis (g : ℝ → ℝ) (n : ℕ) (r : ℝ) :
    (∫ w : Euc (n+1), g (‖w‖^2)*Real.cos (inner ℝ (EuclideanSpace.single 0 r) w)) =
    ∫ p : ℝ × (Fin n → ℝ), g (p.1^2+∑ i, (p.2 i)^2)*Real.cos (r*p.1) ∂(volume.prod volume) := by
  let μ : Fin (n+1) → Measure ℝ := fun _ => volume
  let P := (measurePreserving_piFinSuccAbove μ 0).symm
  let F := fun w : Fin (n+1) → ℝ => g (∑ i, (w i)^2)*Real.cos (r*w 0)
  have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n+1))).integral_comp' F
  have h2 := P.integral_comp' F
  calc
    _ = ∫ w : Fin (n+1) → ℝ, F w := by
      simpa [F, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_single_left] using h1
    _ = _ := by
      simp [F, P, μ, MeasureTheory.volume_pi, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Fin.sum_univ_succ, Fin.insertNth_zero, Fin.zero_succAbove] at h2 ⊢
      exact h2.symm

private theorem product_eq_iterate (g : ℝ → ℝ)
    (hi : ∀ n x, 0 ≤ x → Integrable (fun w : Fin n → ℝ => g (x+∑ i, (w i)^2)))
    (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    productRadialIntegral g n x = (radialMarginal^[n]) g x := by
  induction n generalizing x with
  | zero => simp [productRadialIntegral, MeasureTheory.volume_pi, Measure.real, Measure.pi_univ]
  | succ n ih =>
    rw [productRadialIntegral_succ g n x (hi _ x hx), Function.iterate_succ_apply']
    exact radialMarginal_congr_nonneg _ _ ih x hx

private theorem split_integrable (g : ℝ → ℝ) (n : ℕ) (r : ℝ)
    (hi : Integrable (fun w : Fin (n+1) → ℝ => g (∑ i, (w i)^2))) :
    Integrable (fun p : ℝ × (Fin n → ℝ) => g (p.1^2+∑ i, (p.2 i)^2)*Real.cos (r*p.1))
      (volume.prod volume) := by
  let μ : Fin (n+1) → Measure ℝ := fun _ => volume
  let P := (measurePreserving_piFinSuccAbove μ 0).symm
  have h := P.integrable_comp_of_integrable (by simpa [μ, MeasureTheory.volume_pi] using hi :
    Integrable (fun w : Fin (n+1) → ℝ => g (∑ i, (w i)^2)) (Measure.pi μ))
  have hj : Integrable (fun p : ℝ × (Fin n → ℝ) => g (p.1^2+∑ i, (p.2 i)^2))
      (volume.prod volume) := by
    simpa [P, μ, Function.comp_def, MeasureTheory.volume_pi, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.sum_univ_succ, Fin.insertNth_zero, Fin.zero_succAbove] using h
  refine hj.norm.mono' (hj.aestronglyMeasurable.mul (by fun_prop)) ?_
  filter_upwards [] with p
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

theorem radialRepresentation_of_iterated_marginal (f : EvenSchwartzProfile) (g : ℝ → ℝ) (n : ℕ)
    (hi : ∀ k x, 0 ≤ x → Integrable (fun w : Fin k → ℝ => g (x+∑ i, (w i)^2)))
    (hm : ∀ x ≥ 0, (radialMarginal^[n]) g x = f.1 (Real.sqrt x)) (z : Euc (n+1)) :
    (∫ w : Euc (n+1), g (‖w‖^2)*Real.cos (inner ℝ z w)) / (Real.sqrt Real.pi)^n =
      radialCharacteristic f ‖z‖ := by
  let e : Euc (n+1) := EuclideanSpace.single 0 ‖z‖
  have he : ‖z‖ = ‖e‖ := by simp [e, EuclideanSpace.single]
  rw [radial_cosine_equal_norm g z e he, split_axis]
  apply product_cosine_axis_representation
  · intro t
    rw [product_eq_iterate g hi n (t^2) (sq_nonneg t), hm _ (sq_nonneg t), Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, f.2 t]
  · apply split_integrable
    simpa using hi (n+1) 0 le_rfl


private def Rapid (g : ℝ → ℝ) := ∀ k : ℕ, ∃ C : ℝ, ∀ x ≥ 0,
    (1+Real.sqrt x)^k * ‖g x‖ ≤ C

private theorem signed_rapid (f : EvenSchwartzProfile) (m : ℕ) :
    Rapid (signedRadialProfile f m) := by
  intro k
  let h := (evenRadialIterate f m).1
  refine ⟨2^k * ((Finset.Iic (k,0)).sup (fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) h), fun x hx => ?_⟩
  have H := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,0))
    (k := k) (n := 0) le_rfl le_rfl h (Real.sqrt x)
  simpa [signedRadialProfile, h, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x)] using H

private theorem weighted_bound {g : ℝ → ℝ} {k : ℕ} {C : ℝ}
    (H : ∀ x ≥ 0, (1+Real.sqrt x)^k * ‖g x‖ ≤ C)
    {x r : ℝ} (hr : 0 ≤ r) (h : r^2 ≤ x) :
    ‖g x‖ ≤ C / (1+r)^k := by
  have hx : 0 ≤ x := (sq_nonneg r).trans h
  have hs : r ≤ Real.sqrt x := by nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)).trans (H _ hx)

private theorem polynomial_envelope {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (C : ℝ) (k : ℕ) (hk : Module.finrank ℝ V < k) :
    Integrable (fun w : V => C / (1+‖w‖)^k) μ := by
  have H := (integrable_one_add_norm (μ := μ) (r := (k : ℝ)) (by exact_mod_cast hk)).const_mul C
  convert H using 1
  funext w
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_eq_mul_inv]

private theorem rapid_lift_integrable {g : ℝ → ℝ} (hr : Rapid g)
    (hc : Continuous (fun x => g (max x 0))) (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Integrable (fun w : Fin k → ℝ => g (x+∑ i, (w i)^2)) := by
  obtain ⟨C, H⟩ := hr (k+1)
  have hj : Integrable (fun w : Euc k => g (x+‖w‖^2)) := by
    apply (polynomial_envelope (volume : Measure (Euc k)) C (k+1) (by simp)).mono'
    · have h := hc.comp (show Continuous (fun w : Euc k => x+‖w‖^2) by fun_prop)
      simpa [Function.comp_def, max_eq_left (add_nonneg hx (sq_nonneg _))] using h.aestronglyMeasurable
    · filter_upwards [] with w
      exact weighted_bound H (norm_nonneg w) (by linarith)
  have H' := (PiLp.volume_preserving_toLp (Fin k)).integrable_comp_of_integrable hj
  simpa [Function.comp_def, EuclideanSpace.real_norm_sq_eq] using H'

private theorem marginal_continuous {g : ℝ → ℝ} (hr : Rapid g) (hc : Continuous g) :
    Continuous (fun x => radialMarginal g (max x 0)) := by
  obtain ⟨C,H⟩ := hr 2
  apply Continuous.div_const
  apply continuous_iff_continuousAt.2
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => C / (1+‖t‖)^2)
  · exact .of_forall fun y => (hc.comp (show Continuous (fun t : ℝ => max y 0+t^2) by fun_prop)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro y
    filter_upwards [] with t
    exact weighted_bound H (norm_nonneg t) (by rw [Real.norm_eq_abs, sq_abs]; linarith [le_max_right y (0:ℝ)])
  · exact polynomial_envelope volume C 2 (by simp)
  · filter_upwards [] with t
    exact (hc.comp (show Continuous (fun y : ℝ => max y 0+t^2) by fun_prop)).continuousAt

private theorem marginal_rapid {g : ℝ → ℝ} (hr : Rapid g) (hc : Continuous g) :
    Rapid (radialMarginal g) := by
  intro k
  obtain ⟨C,H⟩ := hr (k+2)
  let B := fun t : ℝ => C / (1+‖t‖)^2
  have hB : Integrable B := polynomial_envelope volume C 2 (by simp)
  refine ⟨(∫ t, B t) / Real.sqrt Real.pi, ?_⟩
  intro x hx
  let A := (1+Real.sqrt x)^k
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpt (t : ℝ) : ‖A*g (x+t^2)‖ ≤ B t := by
    have hy : 0 ≤ x+t^2 := by positivity
    have h1 := Real.sqrt_le_sqrt (show x ≤ x+t^2 by nlinarith [sq_nonneg t])
    have h2 : ‖t‖ ≤ Real.sqrt (x+t^2) := by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hA]
    apply (le_div_iff₀ (by positivity : 0 < (1+‖t‖)^2)).2
    calc
      _ = (A*(1+‖t‖)^2)*‖g (x+t^2)‖ := by ring
      _ ≤ ((1+Real.sqrt (x+t^2))^k*(1+Real.sqrt (x+t^2))^2)*‖g (x+t^2)‖ := by
        dsimp [A]
        gcongr <;> assumption
      _ ≤ C := by rw [← pow_add]; exact H _ hy
  have hi := hB.mono' (show AEStronglyMeasurable (fun t : ℝ => A*g (x+t^2)) volume from
    (continuous_const.mul (hc.comp (show Continuous (fun t : ℝ => x+t^2) by fun_prop))).aestronglyMeasurable)
    (Eventually.of_forall hpt)
  have hb := (norm_integral_le_integral_norm (μ := volume) (fun t : ℝ => A*g (x+t^2))).trans
    (integral_mono hi.norm hB hpt)
  rw [integral_const_mul, norm_mul, Real.norm_eq_abs A, abs_of_nonneg hA] at hb
  change A*‖(∫ t : ℝ, g (x+t^2))/Real.sqrt Real.pi‖ ≤ _
  rw [norm_div, Real.norm_eq_abs (Real.sqrt Real.pi), abs_of_nonneg (Real.sqrt_nonneg _), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _)


private theorem normalized_dimension_iff (f : EvenSchwartzProfile) (g : ℝ → ℝ) (n : ℕ)
    (hr : Rapid g) (hc : Continuous (fun x => g (max x 0)))
    (hm : ∀ x ≥ 0, (radialMarginal^[n]) g x = f.1 (Real.sqrt x)) :
    dimensionAdmissible (radialCharacteristic f) (n+1) ↔ ∀ x ≥ 0, 0 ≤ g x := by
  let D := (Real.sqrt Real.pi)^n
  have hD : 0 < D := by dsimp [D]; positivity
  let S := fun w : Euc (n+1) => g (‖w‖^2)/D
  have hS : Integrable S := by
    have hh := rapid_lift_integrable hr hc (n+1) 0 le_rfl
    have ho := (PiLp.volume_preserving_ofLp (Fin (n+1))).integrable_comp_of_integrable hh
    simpa [S, Function.comp_def, EuclideanSpace.real_norm_sq_eq] using ho.div_const D
  have hCont : Continuous S := by
    have hh := (hc.comp (show Continuous (fun w : Euc (n+1) => ‖w‖^2) by fun_prop)).div_const D
    simpa [S, Function.comp_def, max_eq_left (sq_nonneg _)] using hh
  have hEven (w : Euc (n+1)) : S (-w) = S w := by simp [S]
  have hRep (z : Euc (n+1)) :
      (∫ w, S w * Real.cos (inner ℝ z w)) = radialCharacteristic f ‖z‖ := by
    rw [← radialRepresentation_of_iterated_marginal f g n (rapid_lift_integrable hr hc) hm z]
    simp only [S, div_mul_eq_mul_div, integral_div, D]
  have equiv := even_cosine_transform_positive_iff S hS hEven hCont
  simp only [hRep] at equiv
  have distEq (x y : Euc (n+1)) :
      ‖x-y‖ = euclideanDistance (n+1) (ofLp x) (ofLp y) := by
    rw [← Real.sqrt_sq (norm_nonneg (x-y)), EuclideanSpace.real_norm_sq_eq]
    rfl
  constructor
  · intro h x hx
    have hpos : realPositiveKernel (fun x y : Euc (n+1) => radialCharacteristic f ‖x-y‖) := by
      intro N p a
      simpa only [distEq] using h N (fun i => ofLp (p i)) a
    have hval := equiv.mp hpos (EuclideanSpace.single 0 (Real.sqrt x))
    have he : ‖(EuclideanSpace.single 0 (Real.sqrt x) : Euc (n+1))‖ = Real.sqrt x := by
      simp [EuclideanSpace.single, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    change 0 ≤ g _ / D at hval
    rw [he, Real.sq_sqrt hx] at hval
    by_contra! hneg
    exact (not_lt_of_ge hval) (div_neg_of_neg_of_pos hneg hD)
  · intro h N p a
    have hpos := equiv.mpr (fun w => div_nonneg (h _ (sq_nonneg ‖w‖)) hD.le)
    simpa only [distEq, ofLp_toLp] using hpos N (fun i => toLp 2 (p i)) a

theorem paperIX_odd_dimension_iff (f : EvenSchwartzProfile) (m : ℕ) :
    dimensionAdmissible (radialCharacteristic f) (2*m+1) ↔
      ∀ x ≥ 0, 0 ≤ oddSpectrumProfile f m x := by
  apply normalized_dimension_iff f _ (2*m)
  · exact signed_rapid f m
  · exact (signedRadialProfile_continuous f m).comp (continuous_id.max continuous_const)
  · exact actual_odd_dimension_marginal f m

theorem paperIX_even_dimension_iff (f : EvenSchwartzProfile) (m : ℕ) :
    dimensionAdmissible (radialCharacteristic f) (2*m+2) ↔
      ∀ x ≥ 0, 0 ≤ evenSpectrumProfile f m x := by
  apply normalized_dimension_iff f _ (2*m+1)
  · have he : evenSpectrumProfile f m = radialMarginal (signedRadialProfile f (m+1)) :=
      funext fun x => (radialMarginal_eq_abel _ x).symm
    rw [he]
    exact marginal_rapid (signed_rapid f (m+1)) (signedRadialProfile_continuous f (m+1))
  · simpa only [evenSpectrumProfile, ← radialMarginal_eq_abel] using
      marginal_continuous (signed_rapid f (m+1)) (signedRadialProfile_continuous f (m+1))
  · exact actual_even_dimension_marginal f m

#print axioms paperIX_odd_dimension_iff
#print axioms paperIX_even_dimension_iff


/-- Paper IX candidate at squared radius x in dimension n+1. -/
noncomputable def dimensionSpectrum (f : EvenSchwartzProfile) (n : ℕ) (x : ℝ) : ℝ :=
  if n % 2 = 0 then oddSpectrumProfile f (n/2) x else evenSpectrumProfile f (n/2) x

theorem paperIX_general_dimension (f : EvenSchwartzProfile) (n : ℕ) :
    dimensionAdmissible (radialCharacteristic f) (n+1) ↔
      ∀ x ≥ 0, 0 ≤ dimensionSpectrum f n x := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hd : n+1 = 2*(n/2)+1 := by omega
    simp only [dimensionSpectrum, h, if_true]
    rw [hd]
    exact paperIX_odd_dimension_iff f (n/2)
  · have hd : n+1 = 2*(n/2)+2 := by omega
    simp only [dimensionSpectrum, h, Nat.one_ne_zero, if_false]
    rw [hd]
    exact paperIX_even_dimension_iff f (n/2)

#print axioms paperIX_general_dimension


private theorem dimensionSpectrum_data (f : EvenSchwartzProfile) (n : ℕ) :
    Rapid (dimensionSpectrum f n) ∧ Continuous (fun x => dimensionSpectrum f n (max x 0)) ∧
    (∀ x ≥ 0, (radialMarginal^[n]) (dimensionSpectrum f n) x = f.1 (Real.sqrt x)) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hg : dimensionSpectrum f n = signedRadialProfile f (n/2) := by
      funext x
      simp [dimensionSpectrum, h, oddSpectrumProfile]
    rw [hg]
    refine ⟨signed_rapid f _, (signedRadialProfile_continuous f _).comp
      (continuous_id.max continuous_const), ?_⟩
    have hn : 2*(n/2) = n := by omega
    simpa only [hn] using actual_odd_dimension_marginal f (n/2)
  · let g := signedRadialProfile f (n/2+1)
    have hg : dimensionSpectrum f n = radialMarginal g := by
      funext x
      simpa [dimensionSpectrum, h, evenSpectrumProfile, g] using (radialMarginal_eq_abel g x).symm
    rw [hg]
    refine ⟨marginal_rapid (signed_rapid f _) (signedRadialProfile_continuous f _),
      marginal_continuous (signed_rapid f _) (signedRadialProfile_continuous f _), ?_⟩
    have ha : radialMarginal g = rightAbel g := funext (radialMarginal_eq_abel g)
    rw [ha]
    have hn : 2*(n/2)+1 = n := by omega
    simpa only [hn, g] using actual_even_dimension_marginal f (n/2)

/-- Angular-frequency Fourier representation of the actual constructed density in every direction. -/
theorem paperIX_full_cosine_representation (f : EvenSchwartzProfile) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin (n+1))) :
    (∫ w : EuclideanSpace ℝ (Fin (n+1)),
      (dimensionSpectrum f n (‖w‖^2)/(Real.sqrt Real.pi)^n)*Real.cos (inner ℝ z w)) =
    radialCharacteristic f ‖z‖ := by
  obtain ⟨hr,hc,hm⟩ := dimensionSpectrum_data f n
  simpa only [div_mul_eq_mul_div, integral_div] using
    radialRepresentation_of_iterated_marginal f _ n (rapid_lift_integrable hr hc) hm z

#print axioms paperIX_full_cosine_representation

#print axioms radial_cosine_equal_norm
#print axioms radialRepresentation_of_iterated_marginal
end PaperIXRepresentation


section ExplicitGaussianMixtures
open MeasureTheory Filter Complex Module
open scoped BigOperators Topology
theorem integral_cos_inner_mul_gaussian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (a : ℝ) (ha : 0 < a) (w : V) :
    ∫ v : V, Real.cos (inner ℝ w v) * Real.exp (-a * ‖v‖ ^ 2) =
      (Real.pi / a) ^ ((finrank ℝ V : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (4 * a)) := by
  have hb : 0 < (a : ℂ).re := by simpa using ha
  have H := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := V) hb Complex.I w
  have hint := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) hb Complex.I w
  have hz : ∀ v : V, -(a : ℂ) * (‖v‖ : ℂ) ^ 2 + Complex.I * (inner ℝ w v : ℂ) =
      ((-a * ‖v‖ ^ 2 : ℝ) : ℂ) + ((inner ℝ w v : ℝ) : ℂ) * Complex.I := by
    intro v
    push_cast
    ring
  have hre : (∫ v : V, cexp (-(a : ℂ) * (‖v‖ : ℂ) ^ 2 + Complex.I * (inner ℝ w v : ℂ))).re =
      ∫ v : V, Real.cos (inner ℝ w v) * Real.exp (-a * ‖v‖ ^ 2) := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
    apply integral_congr_ae
    filter_upwards [] with v
    rw [Complex.reCLM_apply, hz v, Complex.exp_re]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    simp only [mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
    ring
  have hR : ((Real.pi : ℂ) / (a : ℂ)) ^ ((finrank ℝ V : ℂ) / 2) *
      cexp (Complex.I ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * (a : ℂ))) =
      (((Real.pi / a) ^ ((finrank ℝ V : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (4 * a)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_exp,
      Complex.I_sq]
    first | (push_cast; ring_nf) | push_cast | simp
  rw [← hre, H, hR, Complex.ofReal_re]


theorem integrable_cos_inner_mul_gaussian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (a : ℝ) (ha : 0 < a) (w : V) :
    Integrable (fun v : V => Real.cos (inner ℝ w v) * Real.exp (-a * ‖v‖ ^ 2)) := by
  have hb : 0 < (a : ℂ).re := by simpa using ha
  have hint := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) hb Complex.I w
  refine hint.re.congr (Eventually.of_forall fun v => ?_)
  have hz : -(a : ℂ) * (‖v‖ : ℂ) ^ 2 + Complex.I * (inner ℝ w v : ℂ) =
      ((-a * ‖v‖ ^ 2 : ℝ) : ℂ) + ((inner ℝ w v : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  show RCLike.re (cexp (-(a : ℂ) * (‖v‖ : ℂ) ^ 2 + Complex.I * (inner ℝ w v : ℂ))) = _
  rw [RCLike.re_to_complex, hz, Complex.exp_re]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  simp only [mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
  ring

private theorem scale_factor (s : ℝ) (hs : 0 < s) (d : ℕ) :
    s^d * (Real.pi / s^2)^((d:ℝ)/2) = Real.pi^((d:ℝ)/2) := by
  have h : (s^2)^((d:ℝ)/2) = s^d := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]
    push_cast
    rw [show (2:ℝ)*((d:ℝ)/2) = d by ring, Real.rpow_natCast]
  rw [Real.div_rpow Real.pi_pos.le (sq_nonneg _), h]
  field_simp

noncomputable def mixtureKernel {N : ℕ} (c s : Fin N → ℝ) (r : ℝ) : ℝ :=
  ∑ i, c i * Real.exp (-r^2/(4*(s i)^2))

noncomputable def mixtureSpectrum {N : ℕ} (c s : Fin N → ℝ) (d : ℕ) (u : ℝ) : ℝ :=
  ∑ i, c i * (s i)^d * Real.exp (-(s i)^2*u)

theorem mixture_dimension_iff {N : ℕ} (c s : Fin N → ℝ) (hs : ∀ i, 0 < s i)
    (n : ℕ) : dimensionAdmissible (mixtureKernel c s) (n+1) ↔
    ∀ u ≥ 0, 0 ≤ mixtureSpectrum c s (n+1) u := by
  let V := EuclideanSpace ℝ (Fin (n+1))
  let P := Real.pi^(((n+1 : ℕ):ℝ)/2)
  have hP : 0 < P := by dsimp [P]; positivity
  let g := fun w : V => mixtureSpectrum c s (n+1) (‖w‖^2)/P
  have hInt (i : Fin N) : Integrable (fun w : V => Real.exp (-(s i)^2*‖w‖^2)) := by
    simpa using integrable_cos_inner_mul_gaussian ((s i)^2) (sq_pos_of_pos (hs i)) (0 : V)
  have hg : Integrable g := (integrable_finset_sum _ (fun i _ => (hInt i).const_mul (c i*(s i)^(n+1)))).div_const P
  have he (w : V) : g (-w) = g w := by simp [g]
  have hc : Continuous g := by unfold g mixtureSpectrum; fun_prop
  have hrep (z : V) : (∫ w, g w * Real.cos (inner ℝ z w)) = mixtureKernel c s ‖z‖ := by
    have heq (w : V) : g w * Real.cos (inner ℝ z w) =
        (∑ i, (c i*(s i)^(n+1))*(Real.cos (inner ℝ z w)*Real.exp (-(s i)^2*‖w‖^2)))/P := by
      simp only [g, mixtureSpectrum, div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [heq]
    rw [integral_div, integral_finset_sum _ (fun i _ =>
      (integrable_cos_inner_mul_gaussian ((s i)^2) (sq_pos_of_pos (hs i)) z).const_mul _)]
    apply (div_eq_iff hP.ne').2
    unfold mixtureKernel
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, integral_cos_inner_mul_gaussian _ (sq_pos_of_pos (hs i))]
    have hdim : finrank ℝ V = n+1 := by simp [V]
    rw [hdim]
    have H := scale_factor (s i) (hs i) (n+1)
    dsimp [P]
    linear_combination c i * Real.exp (-‖z‖^2/(4*(s i)^2)) * H
  have E := even_cosine_transform_positive_iff g hg he hc
  simp only [hrep] at E
  have hd (x y : V) : ‖x-y‖ = euclideanDistance (n+1) (WithLp.ofLp x) (WithLp.ofLp y) := by
    rw [← Real.sqrt_sq (norm_nonneg (x-y)), EuclideanSpace.real_norm_sq_eq]
    rfl
  constructor
  · intro h u hu
    have hpos : realPositiveKernel (fun x y : V => mixtureKernel c s ‖x-y‖) := by
      intro N p a
      simpa only [hd] using h N (fun i => WithLp.ofLp (p i)) a
    have hv := E.mp hpos (EuclideanSpace.single 0 (Real.sqrt u))
    have hnorm : ‖(EuclideanSpace.single 0 (Real.sqrt u) : V)‖ = Real.sqrt u := by
      simp [V, EuclideanSpace.single, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    change 0 ≤ mixtureSpectrum c s (n+1) _ / P at hv
    rw [hnorm, Real.sq_sqrt hu] at hv
    by_contra! hn
    exact (not_lt_of_ge hv) (div_neg_of_neg_of_pos hn hP)
  · intro h N p a
    have hpos := E.mpr (fun w => div_nonneg (h _ (sq_nonneg ‖w‖)) hP.le)
    simpa only [hd, WithLp.ofLp_toLp] using hpos N (fun i => WithLp.toLp 2 (p i)) a

#print axioms mixture_dimension_iff

-- A global envelope for a broad Gaussian plus narrower signed components.
theorem mixture_exact_cutoff {N : ℕ} (c s : Fin N → ℝ) (hs : ∀ i, 1 ≤ s i) (n : ℕ)
    (hadmit : (∑ i, |c i| * (s i)^(n+1)) ≤ 1)
    (hfail : 1 + (∑ i, c i * (s i)^(n+2)) < 0) :
    dimensionAdmissible (mixtureKernel (Fin.cons 1 c) (Fin.cons 1 s)) (n+1) ∧
    ¬dimensionAdmissible (mixtureKernel (Fin.cons 1 c) (Fin.cons 1 s)) (n+2) := by
  have hpos (i : Fin (N+1)) : 0 < (Fin.cons (1:ℝ) s : Fin (N+1) → ℝ) i := by
    refine Fin.cases (by norm_num) (fun j => ?_) i
    simpa using lt_of_lt_of_le zero_lt_one (hs j)
  constructor
  · apply (mixture_dimension_iff _ _ hpos n).2
    intro u hu
    simp only [mixtureSpectrum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      one_pow, one_mul, neg_one_mul]
    have hterm (i : Fin N) : -( |c i| * (s i)^(n+1) * Real.exp (-u)) ≤
        c i * (s i)^(n+1) * Real.exp (-(s i)^2*u) := by
      have hn : 0 ≤ s i := (hs i).trans' zero_le_one
      have he : Real.exp (-(s i)^2*u) ≤ Real.exp (-u) := by
        apply Real.exp_le_exp.mpr
        have hsq : 1 ≤ (s i)^2 := by nlinarith [hs i, sq_nonneg (s i-1)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hsq) hu]
      have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ |c i| * (s i)^(n+1) by positivity)
      have hh' := mul_le_mul_of_nonneg_right (neg_abs_le (c i))
        (show 0 ≤ (s i)^(n+1)*Real.exp (-(s i)^2*u) by positivity)
      linarith only [hh,hh',show -( |c i| * (s i)^(n+1)*Real.exp (-(s i)^2*u)) =
        -|c i| * ((s i)^(n+1)*Real.exp (-(s i)^2*u)) by ring,
        show c i*((s i)^(n+1)*Real.exp (-(s i)^2*u)) =
        c i*(s i)^(n+1)*Real.exp (-(s i)^2*u) by ring]
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at hsum
    linarith [mul_le_mul_of_nonneg_right hadmit (Real.exp_pos (-u)).le]
  · intro h
    have hz := (mixture_dimension_iff _ _ hpos (n+1)).1 h 0 le_rfl
    simp [mixtureSpectrum, Fin.sum_univ_succ] at hz
    exact (not_lt_of_ge hz) hfail

theorem moment_matched_example_capacity_three :
    let c : Fin 3 → ℝ := ![-1/7741440,5/30965760,-1/30965760]
    let s : Fin 3 → ℝ := ![64,32,16]
    dimensionAdmissible (mixtureKernel (Fin.cons 1 c) (Fin.cons 1 s)) 3 ∧
    ¬dimensionAdmissible (mixtureKernel (Fin.cons 1 c) (Fin.cons 1 s)) 4 := by
  apply mixture_exact_cutoff (n := 2)
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ, abs_of_neg]
  · norm_num [Fin.sum_univ_succ]

#print axioms mixture_exact_cutoff
#print axioms moment_matched_example_capacity_three


-- The common 1/sqrt(pi) factor normalizes the Gaussian comparator.
noncomputable def mixtureInput {N : ℕ} (c s : Fin N → ℝ) (t : ℝ) : ℝ :=
  (∑ i, c i * s i * Real.exp (-((s i)*t)^2)) / Real.sqrt Real.pi

theorem mixture_input_moment {N : ℕ} (c s : Fin N → ℝ) (hs : ∀ i, 0 < s i) (k : ℕ) :
    (∫ t : ℝ, t^k * mixtureInput c s t) =
    ((∑ i, c i / (s i)^k) / Real.sqrt Real.pi) * ∫ t : ℝ, t^k * Real.exp (-t^2) := by
  let F := fun t : ℝ => t^k * Real.exp (-t^2)
  have hi (i : Fin N) : Integrable (fun t : ℝ => t^k*(c i*s i*Real.exp (-(s i*t)^2))) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq (sq_pos_of_pos (hs i))
      (show (-1:ℝ)< (k:ℝ) by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])).const_mul (c i*s i)
    simp only [Real.rpow_natCast] at h
    convert h using 1
    funext t
    rw [mul_pow]
    ring_nf
  have term (i : Fin N) :
      (∫ t : ℝ, t^k*(c i*s i*Real.exp (-(s i*t)^2))) =
        c i/(s i)^k * ∫ t : ℝ, F t := by
    have he (t : ℝ) : t^k*(c i*s i*Real.exp (-(s i*t)^2)) =
        (c i*s i/(s i)^k)*F (s i*t) := by
      dsimp [F]
      rw [mul_pow]
      field_simp [(hs i).ne'] <;> ring
    simp_rw [he]
    rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr (hs i)), smul_eq_mul]
    field_simp [(hs i).ne'] <;> ring
  simp only [mixtureInput, ← mul_div_assoc, Finset.mul_sum, integral_div,
    integral_finset_sum _ (fun i _ => hi i), term, ← Finset.sum_mul]
  dsimp [F]
  ring

#print axioms mixture_input_moment


-- Exact rational design, m=12, delta=2^-13. Consecutive coefficients
-- of prod_{j=0}^{11}(1-z/4^j) follow the Gaussian binomial recurrence.
private def stencil12 : ℕ → ℚ
  | 0 => 1
  | i+1 => -stencil12 i * (1/4:ℚ)^i * (1-(1/4:ℚ)^(12-i)) / (1-(1/4:ℚ)^(i+1))

private def amplitude9 : ℚ := 2 / (∏ j : Fin 12, (1-(1/1024:ℚ)*(1/4:ℚ)^(j:ℕ)))
private def qWeight9 (i : Fin 13) : ℚ := -amplitude9*(1/8192:ℚ)^10*stencil12 i
private def qScale9 (i : Fin 13) : ℚ := (8192:ℚ)/2^(i:ℕ)

noncomputable def weight9 (i : Fin 13) : ℝ := (qWeight9 i : ℝ)
noncomputable def scale9 (i : Fin 13) : ℝ := (qScale9 i : ℝ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem rational_nine_certificate :
    (∀ i, (1:ℚ) ≤ qScale9 i) ∧
    (∑ i, |qWeight9 i| * (qScale9 i)^9) ≤ 1 ∧
    1 + (∑ i, qWeight9 i * (qScale9 i)^10) = -1 ∧
    (∀ k : Fin 12, (∑ i, qWeight9 i/(qScale9 i)^(2*(k:ℕ))) = 0) := by
  decide +kernel

theorem matched23_capacity_nine :
    dimensionAdmissible (mixtureKernel (Fin.cons 1 weight9) (Fin.cons 1 scale9)) 9 ∧
    ¬dimensionAdmissible (mixtureKernel (Fin.cons 1 weight9) (Fin.cons 1 scale9)) 10 := by
  obtain ⟨hs,ha,he,_⟩ := rational_nine_certificate
  apply mixture_exact_cutoff (n := 8)
  · intro i
    dsimp [scale9]
    exact_mod_cast hs i
  · change (∑ i, |(qWeight9 i : ℝ)| * (qScale9 i : ℝ)^9) ≤ 1
    exact_mod_cast ha
  · change 1 + (∑ i, (qWeight9 i : ℝ) * (qScale9 i : ℝ)^10) < 0
    have h : 1+(∑ i, qWeight9 i*(qScale9 i)^10) < 0 := by linarith
    exact_mod_cast h

theorem matched23_even_moments (k : Fin 12) :
    (∫ t : ℝ, t^(2*(k:ℕ))*mixtureInput (Fin.cons 1 weight9) (Fin.cons 1 scale9) t) =
    (1/Real.sqrt Real.pi) * ∫ t : ℝ, t^(2*(k:ℕ))*Real.exp (-t^2) := by
  have hp (i : Fin 14) : 0 < (Fin.cons (1:ℝ) scale9 : Fin 14 → ℝ) i := by
    refine Fin.cases (by norm_num) (fun j => ?_) i
    have h := rational_nine_certificate.1 j
    have hh : (1:ℝ) ≤ scale9 j := by dsimp [scale9]; exact_mod_cast h
    simpa using lt_of_lt_of_le zero_lt_one hh
  have hq := rational_nine_certificate.2.2.2 k
  have h0 : (∑ i, weight9 i / (scale9 i)^(2*(k:ℕ))) = 0 := by
    dsimp [weight9,scale9]
    exact_mod_cast hq
  rw [mixture_input_moment _ _ hp, Fin.sum_univ_succ]
  simp [h0]

#print axioms matched23_capacity_nine
#print axioms matched23_even_moments


private theorem odd_moment_zero (h : ℝ → ℝ) (he : ∀ t, h (-t) = h t) (j : ℕ) :
    (∫ t : ℝ, t^(2*j+1)*h t) = 0 := by
  have hn := integral_neg_eq_self (fun t : ℝ => t^(2*j+1)*h t) (volume : Measure ℝ)
  have ho : (fun t : ℝ => (-t)^(2*j+1)*h (-t)) = fun t => -(t^(2*j+1)*h t) := by
    funext t
    simp [he, pow_succ, pow_mul]
  change (∫ t : ℝ, (-t)^(2*j+1)*h (-t)) = _ at hn
  rw [ho, integral_neg] at hn
  linarith

theorem matched23_all_moments (k : ℕ) (hk : k ≤ 23) :
    (∫ t : ℝ, t^k*mixtureInput (Fin.cons 1 weight9) (Fin.cons 1 scale9) t) =
    (1/Real.sqrt Real.pi) * ∫ t : ℝ, t^k*Real.exp (-t^2) := by
  rcases Nat.mod_two_eq_zero_or_one k with he | ho
  · have h := matched23_even_moments ⟨k/2, by omega⟩
    simpa only [show 2*(k/2) = k by omega] using h
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2*j+1 := ⟨k/2, by omega⟩
    rw [odd_moment_zero _ (fun t => by simp [mixtureInput]) j,
        odd_moment_zero (fun t : ℝ => Real.exp (-t^2)) (fun t => by simp) j, mul_zero]

#print axioms matched23_all_moments


theorem mixture_input_cosine_transform {N : ℕ} (c s : Fin N → ℝ) (hs : ∀ i, 0 < s i) (r : ℝ) :
    (∫ t : ℝ, mixtureInput c s t * Real.cos (r*t)) = mixtureKernel c s r := by
  have point (i : Fin N) (t : ℝ) : c i*s i*Real.exp (-(s i*t)^2)*Real.cos (r*t) =
      (c i*s i)*(Real.cos (inner ℝ r t)*Real.exp (-(s i)^2*‖t‖^2)) := by
    simp only [Real.inner_apply, mul_pow, Real.norm_eq_abs, sq_abs, neg_mul]
    rw [mul_comm r t] <;> ring_nf
  have he (t : ℝ) : mixtureInput c s t * Real.cos (r*t) =
      (∑ i, (c i*s i)*(Real.cos (inner ℝ r t)*Real.exp (-(s i)^2*‖t‖^2)))/Real.sqrt Real.pi := by
    simp only [mixtureInput, div_mul_eq_mul_div, Finset.sum_mul, point]
  simp_rw [he]
  rw [integral_div, integral_finset_sum _ (fun i _ =>
    (integrable_cos_inner_mul_gaussian ((s i)^2) (sq_pos_of_pos (hs i)) r).const_mul _)]
  apply (div_eq_iff (Real.sqrt_pos.2 Real.pi_pos).ne').2
  unfold mixtureKernel
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, integral_cos_inner_mul_gaussian _ (sq_pos_of_pos (hs i))]
  have H := scale_factor (s i) (hs i) 1
  simp only [Module.finrank_self, Nat.cast_one, pow_one, Real.norm_eq_abs, sq_abs] at H ⊢
  rw [Real.sqrt_eq_rpow]
  linear_combination c i * Real.exp (-r^2/(4*(s i)^2)) * H

#print axioms mixture_input_cosine_transform

/-- Same input density in the moment equations and the exact capacity assertion. -/
theorem matched23_input_exact_nine :
    let f := mixtureInput (Fin.cons 1 weight9) (Fin.cons 1 scale9)
    let K := fun r : ℝ => ∫ t : ℝ, f t * Real.cos (r*t)
    (∀ k : ℕ, k ≤ 23 → (∫ t : ℝ, t^k*f t) =
      (1/Real.sqrt Real.pi) * ∫ t : ℝ, t^k*Real.exp (-t^2)) ∧
    dimensionAdmissible K 9 ∧ ¬dimensionAdmissible K 10 := by
  refine ⟨matched23_all_moments, ?_⟩
  have hp (i : Fin 14) : 0 < (Fin.cons (1:ℝ) scale9 : Fin 14 → ℝ) i := by
    refine Fin.cases (by norm_num) (fun j => ?_) i
    have h := rational_nine_certificate.1 j
    have hh : (1:ℝ) ≤ scale9 j := by dsimp [scale9]; exact_mod_cast h
    simpa using lt_of_lt_of_le zero_lt_one hh
  simpa only [mixture_input_cosine_transform _ _ hp] using
    (show dimensionAdmissible (mixtureKernel (Fin.cons 1 weight9) (Fin.cons 1 scale9)) 9 ∧
      ¬dimensionAdmissible (mixtureKernel (Fin.cons 1 weight9) (Fin.cons 1 scale9)) 10 from matched23_capacity_nine)
#print axioms matched23_input_exact_nine

end ExplicitGaussianMixtures


section ArbitraryGaussianCutoff
open MeasureTheory Polynomial
open scoped BigOperators

private theorem gaussian_scale_design (D m : ℕ) (hD : 0 < D) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (c s : Fin N → ℝ), (∀ i, 1 ≤ s i) ∧
      (∑ i, |c i| * (s i)^D) < ε ∧
      1 + (∑ i, c i * (s i)^(D+1)) = -1 ∧
      ∀ j < m, (∑ i, c i / (s i)^(2*j)) = 0 := by
  classical
  let root := fun j : ℕ => ((2:ℝ)^(2*j))⁻¹
  let p : Polynomial ℝ := ∏ j ∈ Finset.range m, (X - C (root j))
  let T := (2:ℝ)^(D+1)
  have ht : 1 < T := by dsimp [T]; exact one_lt_pow₀ (by norm_num) (by omega)
  have hp : 0 < p.eval T := by
    simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    apply Finset.prod_pos
    intro i _
    have h : root i ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  have hroot (j : ℕ) (hj : j < m) : p.eval (root j) = 0 := by
    simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hj) (sub_self _)
  let N := p.natDegree+1
  let b := fun i : Fin N => p.coeff (i:ℕ)
  let t := fun i : Fin N => (2:ℝ)^(i:ℕ)
  have evalp (x : ℝ) : (∑ i : Fin N, b i*x^(i:ℕ)) = p.eval x := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range (fun i => p.coeff i * x^i)]
  let A := -2/p.eval T
  let B := ∑ i, |A*b i| * (t i)^D
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (by dsimp [t]; positivity)
  let L := 1+B/ε
  have hL : 1 ≤ L := by dsimp [L]; linarith [div_nonneg hB hε.le]
  have hl : 0 < L := zero_lt_one.trans_le hL
  let c := fun i => (A*b i)/L^(D+1)
  let s := fun i => L*t i
  refine ⟨N,c,s,fun i => one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ (by norm_num)), ?_, ?_, ?_⟩
  · have H (i : Fin N) : |c i| * (s i)^D = (|A*b i| * (t i)^D)/L := by
      simp only [c,s,abs_div,abs_mul,abs_pow,abs_of_pos hl,mul_pow,pow_succ L D]
      field_simp [hl.ne'] <;> ring
    simp_rw [H]
    rw [← Finset.sum_div]
    change B/L < ε
    apply (div_lt_iff₀ hl).2
    dsimp [L]
    field_simp [hε.ne'] <;> nlinarith
  · have H (i : Fin N) : c i*(s i)^(D+1) = A*(b i*T^(i:ℕ)) := by
      dsimp [c,s,t,T]
      rw [mul_pow]
      simp only [← pow_mul]
      rw [Nat.mul_comm (i:ℕ) (D+1)]
      field_simp [hl.ne'] <;> ring
    simp_rw [H]
    rw [← Finset.mul_sum, evalp]
    dsimp [A]
    field_simp [hp.ne'] <;> ring
  · intro j hj
    have H (i : Fin N) : c i / (s i)^(2*j) =
        (A/(L^(D+1)*L^(2*j)))*(b i*(root j)^(i:ℕ)) := by
      dsimp [c,s,t,root]
      rw [mul_pow, inv_pow]
      simp only [← pow_mul]
      rw [Nat.mul_comm (i:ℕ) (2*j)]
      field_simp [hl.ne'] <;> ring
    simp_rw [H]
    rw [← Finset.mul_sum,evalp,hroot j hj,mul_zero]

#print axioms gaussian_scale_design
/-- Prescribe the last admissible dimension and match all Gaussian moments
through an arbitrary finite order, on the actual input to the cosine transform.
The extra envelope can be made arbitrarily small. -/
theorem arbitrary_input_moments_exact_cutoff (D K : ℕ) (hD : 0 < D)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (c s : Fin N → ℝ), (∀ i, 1 ≤ s i) ∧
      (∑ i, |c i| * (s i)^D) < ε ∧
      let f := mixtureInput (Fin.cons 1 c) (Fin.cons 1 s)
      let φ := fun r : ℝ => ∫ t : ℝ, f t * Real.cos (r*t)
      (∀ k : ℕ, k ≤ K → (∫ t : ℝ, t^k*f t) =
        (1/Real.sqrt Real.pi) * ∫ t : ℝ, t^k*Real.exp (-t^2)) ∧
      dimensionAdmissible φ D ∧ ¬dimensionAdmissible φ (D+1) := by
  classical
  cases D with
  | zero => omega
  | succ d =>
    obtain ⟨N,c,s,hs,ha,hf,hm⟩ := gaussian_scale_design (d+1) (K+1)
      (by omega) (min ε 1) (lt_min hε zero_lt_one)
    refine ⟨N,c,s,hs,lt_of_lt_of_le ha (min_le_left _ _), ?_, ?_⟩
    · intro k hk
      have hp (i : Fin (N+1)) : 0 < (Fin.cons (1:ℝ) s : Fin (N+1) → ℝ) i := by
        refine Fin.cases (by norm_num) (fun j => ?_) i
        simpa using lt_of_lt_of_le zero_lt_one (hs j)
      rcases Nat.mod_two_eq_zero_or_one k with he | ho
      · obtain ⟨j,hj,rfl⟩ : ∃ j < K+1, k = 2*j := ⟨k/2, by omega, by omega⟩
        rw [mixture_input_moment _ _ hp, Fin.sum_univ_succ]
        simp [hm j hj]
      · obtain ⟨j,rfl⟩ : ∃ j, k = 2*j+1 := ⟨k/2, by omega⟩
        rw [odd_moment_zero _ (fun t => by simp [mixtureInput]) j,
            odd_moment_zero (fun t : ℝ => Real.exp (-t^2)) (fun t => by simp) j, mul_zero]
    · have hp (i : Fin (N+1)) : 0 < (Fin.cons (1:ℝ) s : Fin (N+1) → ℝ) i := by
        refine Fin.cases (by norm_num) (fun j => ?_) i
        simpa using lt_of_lt_of_le zero_lt_one (hs j)
      have h := mixture_exact_cutoff c s hs d
        (le_trans ha.le (min_le_right ε 1)) (show 1 + (∑ i, c i * (s i)^(d+2)) < 0 by
          rw [hf]; norm_num)
      simpa only [mixture_input_cosine_transform _ _ hp] using h

#print axioms arbitrary_input_moments_exact_cutoff


private theorem mixture_input_error {N : ℕ} (c s : Fin N → ℝ)
    (hs : ∀ i, 1 ≤ s i) (d : ℕ) (t : ℝ) :
    |mixtureInput (Fin.cons 1 c) (Fin.cons 1 s) t -
        Real.exp (-t^2)/Real.sqrt Real.pi| ≤
      (∑ i, |c i| * (s i)^(d+1)) * (Real.exp (-t^2)/Real.sqrt Real.pi) := by
  classical
  have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hterm (i : Fin N) :
      |c i*s i*Real.exp (-(s i*t)^2)| ≤
        |c i| * (s i)^(d+1)*Real.exp (-t^2) := by
    have hi : 0 ≤ s i := zero_le_one.trans (hs i)
    have he : Real.exp (-(s i*t)^2) ≤ Real.exp (-t^2) := by
      apply Real.exp_le_exp.mpr
      rw [mul_pow]
      have hh : 1 ≤ (s i)^2 := one_le_pow₀ (hs i)
      linarith [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg t)]
    have hp : s i ≤ (s i)^(d+1) := by
      rw [pow_succ]
      simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=d) (hs i)) hi
    rw [abs_mul, abs_mul, abs_of_nonneg hi, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp (abs_nonneg _)) he
      (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (pow_nonneg hi _))
  have htotal := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [← Finset.sum_mul] at htotal
  have hid : mixtureInput (Fin.cons 1 c) (Fin.cons 1 s) t -
      Real.exp (-t^2)/Real.sqrt Real.pi =
      (∑ i, c i*s i*Real.exp (-(s i*t)^2))/Real.sqrt Real.pi := by
    simp only [mixtureInput, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul]
    ring
  rw [hid, abs_div, abs_of_pos hsq, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans htotal) hsq.le

/-- A positive, normalized density with arbitrary matching order and exact
capacity can be chosen in any uniform relative neighborhood of the Gaussian. -/
theorem positive_density_moments_exact_cutoff (D K : ℕ) (hD : 0 < D)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, Integrable f ∧ (∫ t : ℝ, f t) = 1 ∧ (∀ t, 0 < f t) ∧
      (∀ t, |f t - Real.exp (-t^2)/Real.sqrt Real.pi| <
        ε * (Real.exp (-t^2)/Real.sqrt Real.pi)) ∧
      (∀ k : ℕ, k ≤ K → (∫ t : ℝ, t^k*f t) =
        (1/Real.sqrt Real.pi) * ∫ t : ℝ, t^k*Real.exp (-t^2)) ∧
      let φ := fun r : ℝ => ∫ t : ℝ, f t * Real.cos (r*t)
      ∀ j : ℕ, dimensionAdmissible φ j ↔ j ≤ D := by
  cases D with
  | zero => omega
  | succ d =>
    obtain ⟨N,c,s,hs,ha,hm,hcap⟩ :=
      arbitrary_input_moments_exact_cutoff (d+1) K (by omega)
        (min ε 1) (lt_min hε zero_lt_one)
    let f := mixtureInput (Fin.cons 1 c) (Fin.cons 1 s)
    let G := fun t : ℝ => Real.exp (-t^2)/Real.sqrt Real.pi
    have hG (t : ℝ) : 0 < G t := div_pos (Real.exp_pos _) (Real.sqrt_pos.2 Real.pi_pos)
    have he (t : ℝ) : |f t - G t| < min ε 1 * G t :=
      lt_of_le_of_lt (mixture_input_error c s hs d t) (mul_lt_mul_of_pos_right ha (hG t))
    have hmass : (∫ t : ℝ, f t) = 1 := by
      have hzero := hm 0 (Nat.zero_le _)
      have hg : (∫ t : ℝ, Real.exp (-t^2)) = Real.sqrt Real.pi := by
        simpa using integral_gaussian (1:ℝ)
      simp only [pow_zero, one_mul] at hzero
      rw [hg] at hzero
      exact hzero.trans (by field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne'])
    refine ⟨f, ?_, hmass, ?_, ?_, hm, ?_⟩
    · by_contra hn
      rw [integral_undef hn] at hmass
      norm_num at hmass
    · intro t
      have h := (abs_lt.mp (he t)).1
      have hle := mul_le_mul_of_nonneg_right (min_le_right ε (1:ℝ)) (hG t).le
      linarith
    · intro t
      exact lt_of_lt_of_le (he t) (mul_le_mul_of_nonneg_right (min_le_left ε 1) (hG t).le)
    · intro φ j
      constructor
      · intro hj
        by_contra hn
        exact hcap.2 (dimensionAdmissible_antitone _ (show d+1+1 ≤ j by omega) hj)
      · intro hj
        exact dimensionAdmissible_antitone _ hj hcap.1

#print axioms positive_density_moments_exact_cutoff

end ArbitraryGaussianCutoff


section OrthogonalStar
open scoped BigOperators

private def starAxis {d : ℕ} (i : Fin d) (t : ℝ) : Fin d → ℝ :=
  fun k => if k = i then t else 0

private theorem star_axis_distance {d : ℕ} (i j : Fin d) (t u : ℝ) :
    euclideanDistance d (starAxis i t) (starAxis j u) =
      if i = j then |t-u| else Real.sqrt (t^2+u^2) := by
  classical
  by_cases h : i = j
  · subst j
    have H (k : Fin d) :
        (starAxis i t k - starAxis i u k)^2 =
          if k = i then (t-u)^2 else 0 := by
      by_cases hk : k = i <;> simp [starAxis, hk]
    simp [euclideanDistance, H, Real.sqrt_sq_eq_abs]
  · have H (k : Fin d) :
        (starAxis i t k - starAxis j u k)^2 =
          (if k = i then t^2 else 0) + (if k = j then u^2 else 0) := by
      by_cases hi : k = i <;> by_cases hj : k = j <;>
        simp_all [starAxis]
    simp [euclideanDistance, H, Finset.sum_add_distrib, h]

private theorem star_sum_row {m : ℕ} (i : Fin m) (a b : ℝ) :
    (∑ l : Fin m, if i = l then a else b) = a + ((m:ℝ)-1)*b := by
  classical
  have H (l : Fin m) : (if i = l then a else b) = b + (if l = i then a-b else 0) := by
    by_cases h : l=i
    · subst l; simp
    · simp [h, Ne.symm h]
  simp_rw [H]
  simp [Finset.sum_add_distrib] <;> ring

private theorem star_fintype_positive {d : ℕ} {K : ℝ → ℝ} (h : dimensionAdmissible K d)
    {I : Type} [Fintype I] (P : I → Fin d → ℝ) (a : I → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * K (euclideanDistance d (P i) (P j)) := by
  classical
  let e := Fintype.equivFin I
  let B := fun i j => a i * a j * K (euclideanDistance d (P i) (P j))
  have hh := h _ (fun i => P (e.symm i)) (fun i => a (e.symm i))
  change 0 ≤ ∑ i, ∑ j, B (e.symm i) (e.symm j) at hh
  have row (i : I) : (∑ j, B i (e.symm j)) = ∑ j, B i j := e.symm.sum_comp (B i)
  simp_rw [row] at hh
  change 0 ≤ ∑ i, ∑ j, B i j
  rwa [e.symm.sum_comp (fun i => ∑ j, B i j)] at hh

set_option maxHeartbeats 500000 in
/-- Full energy of any collection of real-weighted axial shells on m orthogonal
axes and an independently weighted probe on the remaining perpendicular axis.
Offsets may be positive, zero, or negative, so the two-sided star and its center
are included. A single strict negative value excludes the true Euclidean kernel. -/
theorem orthogonal_shell_energy_nonneg (K : ℝ → ℝ) (m n : ℕ)
    (hK : dimensionAdmissible K (m+1)) (t a : Fin n → ℝ) (r b : ℝ) :
    0 ≤ b^2*K 0 +
      2*(m:ℝ)*b*(∑ j, a j*K (Real.sqrt (r^2+(t j)^2))) +
      (m:ℝ)*(∑ j, ∑ k, a j*a k*(K |t j-t k| +
            ((m:ℝ)-1)*K (Real.sqrt ((t j)^2+(t k)^2)))) := by
  classical
  let P : Unit ⊕ (Fin n × Fin m) → Fin (m+1) → ℝ :=
    Sum.elim (fun _ => starAxis 0 r) (fun z => starAxis z.2.succ (t z.1))
  let A : Unit ⊕ (Fin n × Fin m) → ℝ :=
    Sum.elim (fun _ => b) (fun z => a z.1)
  have H := star_fintype_positive hK P A
  have h0 : euclideanDistance (m+1) (starAxis 0 r) (starAxis 0 r) = 0 := by
    simp [star_axis_distance]
  have h1 (j : Fin n) (i : Fin m) :
      euclideanDistance (m+1) (starAxis 0 r) (starAxis i.succ (t j)) =
        Real.sqrt (r^2+(t j)^2) := by simp [star_axis_distance, Ne.symm (Fin.succ_ne_zero i)]
  have h2 (j : Fin n) (i : Fin m) :
      euclideanDistance (m+1) (starAxis i.succ (t j)) (starAxis 0 r) =
        Real.sqrt (r^2+(t j)^2) := by simp [star_axis_distance, add_comm]
  have h3 (j k : Fin n) (i l : Fin m) :
      K (euclideanDistance (m+1) (starAxis i.succ (t j)) (starAxis l.succ (t k))) =
        if i=l then K |t j-t k| else K (Real.sqrt ((t j)^2+(t k)^2)) := by
    by_cases h : i=l
    · subst l; simp [star_axis_distance]
    · simp [star_axis_distance,h]
  have row (j : Fin n) (i : Fin m) (k : Fin n) :
      (∑ l : Fin m, a j*a k*K (euclideanDistance (m+1)
        (starAxis i.succ (t j)) (starAxis l.succ (t k)))) =
      a j*a k*(K |t j-t k| + ((m:ℝ)-1)*K (Real.sqrt ((t j)^2+(t k)^2))) := by
    simp_rw [h3]
    rw [← Finset.mul_sum, star_sum_row]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
    P, A, Sum.elim_inl, Sum.elim_inr, h0, h1, h2, row] at H
  have split (u v w : ℝ) : 2*u*v*w = u*v*w + u*v*w := by ring
  rw [split]
  simpa [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc,
    mul_comm, mul_left_comm, pow_two, add_assoc] using H

#print axioms orthogonal_shell_energy_nonneg

/-- A single strict scalar inequality witnesses nonadmission. The optimized
probe weight is minus the cross term of the unnormalized shell sum. -/
theorem orthogonal_probe_excludes (K : ℝ → ℝ) (m n : ℕ) (hm : 0 < m)
    (h0 : K 0 = 1) (t a : Fin n → ℝ) (r : ℝ)
    (hbad : (∑ j, ∑ k, a j*a k*(K |t j-t k| +
         ((m:ℝ)-1)*K (Real.sqrt ((t j)^2+(t k)^2)))) <
       (m:ℝ)*(∑ j, a j*K (Real.sqrt (r^2+(t j)^2)))^2) :
    ¬dimensionAdmissible K (m+1) := by
  intro hK
  let C := ∑ j, a j*K (Real.sqrt (r^2+(t j)^2))
  let Q := ∑ j, ∑ k, a j*a k*(K |t j-t k| +
                     ((m:ℝ)-1)*K (Real.sqrt ((t j)^2+(t k)^2)))
  have hh := orthogonal_shell_energy_nonneg K m n hK t a r (-((m:ℝ)*C))
  rw [h0] at hh
  change 0 ≤ (-((m:ℝ)*C))^2*1 + 2*(m:ℝ)*(-((m:ℝ)*C))*C + (m:ℝ)*Q at hh
  have hQ : Q < (m:ℝ)*C^2 := hbad
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  nlinarith only [hh, mul_lt_mul_of_pos_left hQ hm']

#print axioms orthogonal_probe_excludes

end OrthogonalStar

end PaperIX

namespace PaperIX.Theorem51
open MeasureTheory Filter
open scoped Topology SchwartzMap
noncomputable section

def gaussian (t : ℝ) := Real.exp (-t^2) / Real.sqrt Real.pi

def matchesMoments (K : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, k ≤ max K 2 →
    (∫ t : ℝ, t^k*f t) =
      (1/Real.sqrt Real.pi) * ∫ t : ℝ, t^k*Real.exp (-t^2)

def cutoff (D : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ j : ℕ, dimensionAdmissible (fun r => ∫ t : ℝ, f t * Real.cos (r*t)) j ↔ j ≤ D

def shape (D : ℕ) (η : ℝ) (f : ℝ → ℝ) : Prop :=
  3 ≤ D → ∀ t : ℝ, deriv (deriv (fun x => Real.log (f x))) t ≤ -η

def regular (D K : ℕ) (η : ℝ) (f : EvenSchwartzProfile) : Prop :=
  Integrable f.1 ∧ (∫ t : ℝ, f.1 t) = 1 ∧ (∀ t, 0 < f.1 t) ∧
  (∀ t, AnalyticAt ℝ (fun x => f.1 x) t) ∧ matchesMoments K f.1 ∧ shape D η f.1

def jet (f : ℝ → ℝ) (j k : ℕ) (t : ℝ) :=
  |t|^j * |iteratedDeriv k f t - iteratedDeriv k gaussian t|

def close (f : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ t, |f t - gaussian t| < ε * gaussian t

/-- The full target, including D = 1,2 without curvature. -/
def Statement (D K : ℕ) (η : ℝ) : Prop :=
  ∃ F : ℕ → EvenSchwartzProfile,
    (∀ n, regular D K η (F n) ∧ cutoff D (F n).1) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, close (F n).1 ε) ∧
    ∀ j k : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ t, jet (F n).1 j k t < ε

def Theorem_5_1 : Prop :=
  ∀ D K : ℕ, 0 < D → ∀ η : ℝ, 0 < η → η < 2 → Statement D K η

theorem exact_iff (f : EvenSchwartzProfile) (d : ℕ) :
    cutoff (d+1) f.1 ↔
      (∀ x ≥ 0, 0 ≤ dimensionSpectrum f d x) ∧
      ∃ x ≥ 0, dimensionSpectrum f (d+1) x < 0 := by
  change (∀ j, dimensionAdmissible (radialCharacteristic f) j ↔ j ≤ d+1) ↔ _
  rw [← paperIX_general_dimension]
  have bad : (∃ x ≥ 0, dimensionSpectrum f (d+1) x < 0) ↔
      ¬dimensionAdmissible (radialCharacteristic f) (d+1+1) := by
    rw [paperIX_general_dimension]
    simp only [not_forall, not_le, exists_prop]
  rw [bad]
  constructor
  · intro h
    exact ⟨(h _).2 le_rfl, fun h' => Nat.not_succ_le_self _ ((h _).1 h')⟩
  · rintro ⟨ha,hb⟩ j
    exact ⟨fun h => le_of_not_gt fun hj => hb (dimensionAdmissible_antitone _ hj h),
      fun hj => dimensionAdmissible_antitone _ hj ha⟩

/-- Single-profile approximation problem with finitely many derivative orders.
The inequalities are global in t and x. -/
def Approximation (d K : ℕ) (η : ℝ) : Prop :=
  ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ f : EvenSchwartzProfile,
    regular (d+1) K η f ∧
    ((∀ x ≥ 0, 0 ≤ dimensionSpectrum f d x) ∧
      ∃ x ≥ 0, dimensionSpectrum f (d+1) x < 0) ∧
    close f.1 ε ∧ ∀ j ≤ m, ∀ k ≤ m, ∀ t, jet f.1 j k t < ε

theorem close_mono {f : ℝ → ℝ} {a b : ℝ} (h : close f a) (hab : a ≤ b) :
    close f b := by
  intro t
  exact (h t).trans_le (mul_le_mul_of_nonneg_right hab (by unfold gaussian; positivity))

theorem finite_orders_iff (d K : ℕ) (η : ℝ) :
    Statement (d+1) K η ↔ Approximation d K η := by
  constructor
  · rintro ⟨F,hF,hc,hj⟩ m ε he
    have hall : ∀ᶠ n in atTop, ∀ j : Fin (m+1), ∀ k : Fin (m+1),
        ∀ t, jet (F n).1 j.val k.val t < ε :=
      eventually_all.mpr fun j => eventually_all.mpr fun k => hj _ _ ε he
    obtain ⟨n,hn,hn'⟩ := ((hc ε he).and hall).exists
    exact ⟨F n,(hF n).1,(exact_iff _ _).mp (hF n).2,hn,
      fun j hj' k hk => hn' ⟨j,Nat.lt_succ_of_le hj'⟩ ⟨k,Nat.lt_succ_of_le hk⟩⟩
  · intro h
    choose F hf using fun n : ℕ => h n (1 / ((n : ℝ)+1)) (by positivity)
    have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨F, fun n => ⟨(hf n).1,(exact_iff _ _).mpr (hf n).2.1⟩, ?_, ?_⟩
    · intro ε he
      filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn
      exact close_mono (hf n).2.2.1 (le_of_lt hn)
    · intro j k ε he
      filter_upwards [lim.eventually (gt_mem_nhds he), eventually_ge_atTop j,
        eventually_ge_atTop k] with n hn hj hk
      exact fun t => lt_trans ((hf n).2.2.2 j hj k hk t) hn

#print axioms exact_iff
#print axioms finite_orders_iff
end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter
open scoped Topology
noncomputable section
variable {N : ℕ}

def bump (b t : ℝ) := Real.exp (-b*t^2)
def slope (b t : ℝ) := (-2*b*t)*bump b t
def bend (b t : ℝ) := (4*b*(b*t^2)-2*b)*bump b t

theorem bump_deriv (b t : ℝ) : HasDerivAt (bump b) (slope b t) t := by
  have h := (((hasDerivAt_id' t).pow 2).const_mul (-b)).exp
  convert h using 1 <;> first | rfl | (simp only [slope,bump,Pi.pow_apply]; ring)

theorem slope_deriv (b t : ℝ) : HasDerivAt (slope b) (bend b t) t := by
  have h := ((hasDerivAt_id' t).const_mul (-2*b)).mul (bump_deriv b t)
  convert h using 1 <;> first | rfl | (simp only [bend,slope,Pi.mul_apply]; ring)

theorem bend_bound (b t : ℝ) (hb : 0 ≤ b) : |bend b t| ≤ 6*b := by
  let z := b*t^2
  have hz : 0 ≤ z := mul_nonneg hb (sq_nonneg t)
  have ha : |4*b*z-2*b| ≤ 6*b*Real.exp z := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) hb
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hb hz]
  unfold bend bump
  rw [abs_mul,abs_of_pos (Real.exp_pos _),neg_mul,Real.exp_neg,← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).2 ha

def ratio (c s : Fin N → ℝ) (t : ℝ) :=
  1 + ∑ i, c i*s i*bump ((s i)^2-1) t
def slopeSum (c s : Fin N → ℝ) (t : ℝ) :=
  ∑ i, c i*s i*slope ((s i)^2-1) t
def bendSum (c s : Fin N → ℝ) (t : ℝ) :=
  ∑ i, c i*s i*bend ((s i)^2-1) t

theorem ratio_deriv (c s : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (ratio c s) (slopeSum c s t) t := by
  unfold ratio slopeSum
  exact (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (bump_deriv ((s i)^2-1) t).const_mul (c i*s i))).const_add 1

theorem slopeSum_deriv (c s : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (slopeSum c s) (bendSum c s t) t := by
  unfold slopeSum bendSum
  exact HasDerivAt.fun_sum fun i _ =>
    (slope_deriv ((s i)^2-1) t).const_mul (c i*s i)

theorem ratio_factor (c s : Fin N → ℝ) (t : ℝ) :
    mixtureInput (Fin.cons 1 c) (Fin.cons 1 s) t = ratio c s t * gaussian t := by
  simp only [mixtureInput, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    one_mul, ratio, gaussian, ← mul_div_assoc, add_mul, Finset.sum_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [bump, mul_assoc (c i * s i), ← Real.exp_add]
  ring_nf

theorem bendSum_bound (c s : Fin N → ℝ) (D : ℕ) (hD : 3 ≤ D)
    (hs : ∀ i, 1 ≤ s i) (t : ℝ) :
    bendSum c s t ≤ 6 * ∑ i, |c i| * (s i)^D := by
  unfold bendSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi : 0 ≤ s i := le_trans zero_le_one (hs i)
  have h := bend_bound ((s i)^2-1) t (sub_nonneg.mpr (one_le_pow₀ (hs i)))
  apply le_trans (le_abs_self _)
  rw [abs_mul, abs_mul, abs_of_nonneg hi]
  calc
    _ ≤ |c i| * s i*(6*(s i)^2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 6*(|c i| * (s i)^3) := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (hs i) hD) (abs_nonneg _)) (by norm_num)

theorem log_curvature (c s : Fin N → ℝ) (hr : ∀ t, 1/2 ≤ ratio c s t)
    (η : ℝ) (hη : η < 2) (hb : ∀ t, bendSum c s t ≤ (2-η)/2) (t : ℝ) :
    deriv (deriv (fun x => Real.log (mixtureInput (Fin.cons 1 c) (Fin.cons 1 s) x))) t ≤ -η := by
  have hp (x : ℝ) : 0 < ratio c s x := by linarith [hr x]
  have hsqrt := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hid : (fun x => Real.log (mixtureInput (Fin.cons 1 c) (Fin.cons 1 s) x)) =
      fun x => Real.log (ratio c s x) + (-(x^2) - Real.log (Real.sqrt Real.pi)) := by
    funext x
    rw [ratio_factor,gaussian,Real.log_mul (hp x).ne' (div_ne_zero (Real.exp_pos _).ne' hsqrt),
      Real.log_div (Real.exp_pos _).ne' hsqrt,Real.log_exp]
  have hd : deriv (fun x => Real.log (ratio c s x) + (-(x^2) - Real.log (Real.sqrt Real.pi))) =
      fun x => slopeSum c s x / ratio c s x + (-2)*x := by
    funext x
    have hquad : HasDerivAt (fun y : ℝ => -(y^2) - Real.log (Real.sqrt Real.pi)) ((-2)*x) x := by
      convert (((hasDerivAt_id' x).pow 2).neg.sub_const (Real.log (Real.sqrt Real.pi))) using 1 <;>
        first | rfl | ring
    exact (((ratio_deriv c s x).log (hp x).ne').add hquad).deriv
  rw [hid,hd]
  have hsecond : HasDerivAt (fun x => slopeSum c s x / ratio c s x + (-2)*x)
      ((bendSum c s t * ratio c s t - slopeSum c s t * slopeSum c s t) /
        (ratio c s t)^2 + (-2)*1) t :=
    ((slopeSum_deriv c s t).div (ratio_deriv c s t) (hp t).ne').add
      ((hasDerivAt_id' t).const_mul (-2))
  rw [hsecond.deriv]
  have hh : bendSum c s t ≤ (2-η)*ratio c s t := by
    nlinarith [hb t, mul_le_mul_of_nonneg_left (hr t) (sub_nonneg.mpr hη.le)]
  rw [show (-2:ℝ)*1 = -2 by ring, ← le_sub_iff_add_le, div_le_iff₀ (sq_pos_of_pos (hp t))]
  nlinarith only [mul_le_mul_of_nonneg_right hh (hp t).le, sq_nonneg (slopeSum c s t)]

#print axioms log_curvature
#print axioms bendSum_bound
end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open scoped SchwartzMap Topology
open Filter MeasureTheory
noncomputable section

/-- Finite polynomial-Gaussian expressions, closed under differentiation. -/
inductive GaussianSpan : (ℝ → ℝ) → Prop
  | atom (b : ℝ) (hb : 0 < b) : GaussianSpan (bump b)
  | add {f g} : GaussianSpan f → GaussianSpan g → GaussianSpan (fun t => f t + g t)
  | scale (a : ℝ) {f} : GaussianSpan f → GaussianSpan (fun t => a * f t)
  | coord {f} : GaussianSpan f → GaussianSpan (fun t => t * f t)

theorem GaussianSpan.smooth {f} (h : GaussianSpan f) : ContDiff ℝ (⊤ : ℕ∞) f := by
  induction h with
  | atom b _ => unfold bump; fun_prop
  | add _ _ hf hg => exact hf.add hg
  | scale a _ hf => exact contDiff_const.mul hf
  | coord _ hf => exact contDiff_id.mul hf

theorem GaussianSpan.diff {f} (h : GaussianSpan f) : GaussianSpan (deriv f) := by
  induction h with
  | atom b hb =>
    have e : deriv (bump b) = fun t => (-2*b)*(t*bump b t) := by
      funext t
      rw [(bump_deriv b t).deriv, slope, mul_assoc]
    rw [e]
    exact .scale _ (.coord (.atom b hb))
  | @add f g hf hg ih ig =>
    have e : deriv (fun t => f t + g t) = fun t => deriv f t + deriv g t :=
      funext fun t => (((hf.smooth.differentiable (by simp)) t).hasDerivAt.add
        ((hg.smooth.differentiable (by simp)) t).hasDerivAt).deriv
    rw [e]
    exact .add ih ig
  | @scale a f hf ih =>
    have e : deriv (fun t => a*f t) = fun t => a*deriv f t :=
      funext fun t => (((hf.smooth.differentiable (by simp)) t).hasDerivAt.const_mul a).deriv
    rw [e]
    exact .scale a ih
  | @coord f hf ih =>
    have e : deriv (fun t => t*f t) = fun t => f t + t*deriv f t := by
      funext t
      erw [((hasDerivAt_id' t).mul ((hf.smooth.differentiable (by simp)) t).hasDerivAt).deriv,one_mul]
    rw [e]
    exact .add hf (.coord ih)

theorem bump_decay (j : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, ∀ t : ℝ, |t|^j * |bump b t| ≤ C := by
  induction j generalizing b with
  | zero =>
    refine ⟨1, fun t => ?_⟩
    rw [pow_zero,one_mul,bump,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  | succ j ih =>
    obtain ⟨C,hC⟩ := ih (b/2) (by positivity)
    refine ⟨C*((1+b)/b),fun t => ?_⟩
    have h1 : |t| * |bump (b/2) t| ≤ (1+b)/b := by
      rw [bump,abs_of_pos (Real.exp_pos _),neg_mul,Real.exp_neg,← div_eq_mul_inv,
        div_le_div_iff₀ (Real.exp_pos _) hb]
      have h2 : |t| ≤ (1+t^2)/2 := by nlinarith [sq_nonneg (|t|-1),sq_abs t]
      have h3 := Real.add_one_le_exp (b/2*t^2)
      nlinarith [mul_le_mul_of_nonneg_left h2 hb.le, mul_le_mul_of_nonneg_left h3 hb.le,
        mul_nonneg (sq_nonneg b) (sq_nonneg t)]
    have e : bump b t = bump (b/2) t * bump (b/2) t := by
      unfold bump
      rw [← Real.exp_add]
      congr 1
      ring
    rw [pow_succ,e,abs_mul,mul_mul_mul_comm]
    exact mul_le_mul (hC t) h1 (by positivity) ((by positivity : 0 ≤ |t|^j * |bump (b/2) t|).trans (hC t))

theorem GaussianSpan.decay {f} (h : GaussianSpan f) (j : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, |t|^j * |f t| ≤ C := by
  induction h generalizing j with
  | atom b hb => exact bump_decay j b hb
  | @add f g _ _ ih ig =>
    obtain ⟨C,hC⟩ := ih j
    obtain ⟨B,hB⟩ := ig j
    refine ⟨C+B, fun t => ?_⟩
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le (f t) (g t)) (pow_nonneg (abs_nonneg t) j))
    rw [mul_add]
    exact add_le_add (hC t) (hB t)
  | scale a _ ih =>
    obtain ⟨C,hC⟩ := ih j
    refine ⟨|a| * C, fun t => ?_⟩
    rw [abs_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC t) (abs_nonneg a)
  | coord _ ih =>
    obtain ⟨C,hC⟩ := ih (j+1)
    refine ⟨C, fun t => ?_⟩
    rw [abs_mul,← mul_assoc,← pow_succ]
    exact hC t

def GaussianSpan.toSchwartz {f} (h : GaussianSpan f) : 𝓢(ℝ, ℝ) where
  toFun := f
  smooth' := h.smooth
  decay' := by
    intro j k
    have H : GaussianSpan (iteratedDeriv k f) := by
      induction k with
      | zero => simpa using h
      | succ n ih => rw [iteratedDeriv_succ]; exact ih.diff
    obtain ⟨C,hC⟩ := H.decay j
    refine ⟨C,fun t => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,Real.norm_eq_abs]
    exact hC t

theorem mixture_span {N : ℕ} (c s : Fin N → ℝ) (hs : ∀ i, 0 < s i) :
    GaussianSpan (mixtureInput c s) := by
  classical
  have hsum (S : Finset (Fin N)) :
      GaussianSpan (fun t => ∑ i ∈ S, c i * s i * Real.exp (-(s i*t)^2)) := by
    induction S using Finset.induction_on with
    | empty =>
      simpa using GaussianSpan.scale 0 (GaussianSpan.atom 1 zero_lt_one)
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      apply GaussianSpan.add _ ih
      have e : (fun t => c i*s i*Real.exp (-(s i*t)^2)) =
          fun t => c i*s i*bump ((s i)^2) t := by
        funext t
        rw [bump, mul_pow,neg_mul]
      rw [e]
      exact .scale _ (.atom _ (sq_pos_of_pos (hs i)))
  have h := GaussianSpan.scale (Real.sqrt Real.pi)⁻¹ (hsum Finset.univ)
  unfold mixtureInput
  simpa only [div_eq_inv_mul] using h

#print axioms GaussianSpan.toSchwartz
#print axioms mixture_span
end
end PaperIX.Theorem51
namespace PaperIX.Theorem51
open MeasureTheory Filter
noncomputable section
def scaledBudget (D : ℕ) (ε : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (N : ℕ) (c s : Fin N → ℝ), (∀ i, 1 ≤ s i) ∧
    (∑ i, |c i| * (s i)^D) < ε ∧ f = mixtureInput (Fin.cons 1 c) (Fin.cons 1 s)

/-- Unconditional curvature, analytic regularity, moments (including variance),
relative approximation and prescribed cutoff, without the all-orders limit. -/
theorem analytic_shape_cutoff (D K : ℕ) (hD : 0 < D) (η : ℝ) (hη : η < 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, GaussianSpan f ∧ Integrable f ∧ (∫ t : ℝ, f t) = 1 ∧ (∀ t, 0 < f t) ∧
      close f ε ∧ matchesMoments K f ∧ cutoff D f ∧ (∀ t, f (-t) = f t) ∧
      (∀ t, AnalyticAt ℝ f t) ∧ shape D η f ∧ scaledBudget D ε f := by
  cases D with
  | zero => omega
  | succ d =>
    obtain ⟨N,c,s,hs,ha,hm,hcap⟩ :=
      arbitrary_input_moments_exact_cutoff (d+1) (max K 2) (by omega)
        (min ε (min (1/2) ((2-η)/12))) (lt_min hε (lt_min (by norm_num) (by linarith)))
    let f := mixtureInput (Fin.cons 1 c) (Fin.cons 1 s)
    let G := fun t : ℝ => Real.exp (-t^2)/Real.sqrt Real.pi
    have hG (t : ℝ) : 0 < G t := div_pos (Real.exp_pos _) (Real.sqrt_pos.2 Real.pi_pos)
    have ha' : (∑ i, |c i| * (s i)^(d+1)) < min ε 1 :=
      lt_min (lt_of_lt_of_le ha (min_le_left _ _))
        (lt_trans (lt_of_lt_of_le ha (min_le_right _ _)) (lt_of_le_of_lt (min_le_left _ _) (by norm_num)))
    have he (t : ℝ) : |f t - G t| < min ε 1 * G t :=
      lt_of_le_of_lt (mixture_input_error c s hs d t) (mul_lt_mul_of_pos_right ha' (hG t))
    have hmass : (∫ t : ℝ, f t) = 1 := by
      have hzero := hm 0 (Nat.zero_le _)
      have hg : (∫ t : ℝ, Real.exp (-t^2)) = Real.sqrt Real.pi := by
        simpa using integral_gaussian (1:ℝ)
      simp only [pow_zero, one_mul] at hzero
      rw [hg] at hzero
      exact hzero.trans (by field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne'])
    have hspan : GaussianSpan f := by
      apply mixture_span
      intro i
      refine Fin.cases (by simp) (fun j => ?_) i
      simpa using lt_of_lt_of_le zero_lt_one (hs j)
    refine ⟨f, hspan, ?_, hmass, ?_, ?_, hm, ?_, ?_, ?_, ?_, ⟨N,c,s,hs,ha.trans_le (min_le_left _ _),rfl⟩⟩
    · by_contra hn
      rw [integral_undef hn] at hmass
      norm_num at hmass
    · intro t
      have h := (abs_lt.mp (he t)).1
      have hle := mul_le_mul_of_nonneg_right (min_le_right ε (1:ℝ)) (hG t).le
      linarith
    · intro t
      exact lt_of_lt_of_le (he t) (mul_le_mul_of_nonneg_right (min_le_left ε 1) (hG t).le)
    · intro j
      constructor
      · intro hj
        by_contra hn
        exact hcap.2 (dimensionAdmissible_antitone _ (show d+1+1 ≤ j by omega) hj)
      · intro hj
        exact dimensionAdmissible_antitone _ hj hcap.1

    · intro t
      simp [f,mixtureInput,mul_neg]
    · intro t
      unfold f mixtureInput
      simp only [div_eq_mul_inv]
      apply AnalyticAt.mul
      · apply Finset.analyticAt_fun_sum
        intro i _
        apply AnalyticAt.mul
        · exact analyticAt_const
        · apply AnalyticAt.rexp'
          fun_prop
      · exact analyticAt_const
    · intro hD3 t
      refine log_curvature c s ?_ η hη ?_ t
      · intro x
        have h1 := mixture_input_error c s hs d x
        rw [ratio_factor] at h1
        have h2 : (∑ i, |c i| * (s i)^(d+1)) ≤ 1/2 :=
          ha.le.trans ((min_le_right _ _).trans (min_le_left _ _))
        change |ratio c s x * G x - G x| ≤ _ * G x at h1
        apply le_of_mul_le_mul_right _ (hG x)
        linarith [(abs_le.mp h1).1, mul_le_mul_of_nonneg_right h2 (hG x).le]
      · intro x
        have h2 : (∑ i, |c i| * (s i)^(d+1)) ≤ (2-η)/12 :=
          ha.le.trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith [bendSum_bound c s (d+1) hD3 hs x]

#print axioms analytic_shape_cutoff
end
end PaperIX.Theorem51


namespace PaperIX.Theorem51
open Filter MeasureTheory
open scoped Topology
noncomputable section

theorem gaussian_span : GaussianSpan gaussian := by
  have h := GaussianSpan.scale (Real.sqrt Real.pi)⁻¹ (GaussianSpan.atom 1 zero_lt_one)
  have e : gaussian = fun x => (Real.sqrt Real.pi)⁻¹ * bump 1 x := by
    funext x
    rw [gaussian,bump,neg_one_mul,div_eq_inv_mul]
  rw [e]
  exact h

/-- Uniform in all scale arrays. The constant depends only on the weight
and derivative orders, not the number of scales. -/
theorem jet_bound (j k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, k < D → ∀ {N : ℕ} (c s : Fin N → ℝ),
      (∀ i, 1 ≤ s i) → ∀ t,
      jet (mixtureInput (Fin.cons 1 c) (Fin.cons 1 s)) j k t ≤
        (∑ i, |c i| * (s i)^D) * C := by
  obtain ⟨C,hC,hb⟩ := gaussian_span.toSchwartz.decay j k
  refine ⟨C+1,by linarith,?_⟩
  intro D hk N c s hs t
  let u (i : Fin N) (x : ℝ) := c i*s i*gaussian (s i*x)
  have e : mixtureInput (Fin.cons 1 c) (Fin.cons 1 s) =
      fun x => gaussian x + ∑ i, u i x := by
    funext x
    simp only [mixtureInput,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,one_mul,
      gaussian,u,add_div,Finset.sum_div,mul_div_assoc]
  have hg : ContDiff ℝ k gaussian := gaussian_span.smooth.of_le (by simp)
  have hu (i : Fin N) : ContDiff ℝ k (u i) :=
    contDiff_const.mul (hg.comp (contDiff_const.mul contDiff_id))
  have hsum : ContDiff ℝ k (fun x => ∑ i, u i x) := by
    fun_prop
  unfold jet
  rw [e,iteratedDeriv_fun_add hg.contDiffAt hsum.contDiffAt,add_sub_cancel_left,
    iteratedDeriv_fun_sum (f := u) (fun i _ => (hu i).contDiffAt)]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hs0 : 0 ≤ s i := zero_le_one.trans (hs i)
  have hweight : |t|^j ≤ |s i*t|^j := by
    rw [abs_mul,abs_of_nonneg hs0]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) (hs i)) j
  have hbase := hb (s i*t)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,Real.norm_eq_abs] at hbase
  change |s i*t|^j * |iteratedDeriv k gaussian (s i*t)| ≤ C at hbase
  unfold u
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul hg,abs_mul,abs_mul,
    abs_mul,abs_of_nonneg hs0,abs_of_nonneg (pow_nonneg hs0 k)]
  calc
    _ = (|c i| * (s i)^(k+1))*(|t|^j * |iteratedDeriv k gaussian (s i*t)|) := by
      rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hs i) hk) (abs_nonneg _))
      ((mul_le_mul_of_nonneg_right hweight (abs_nonneg _)).trans (hbase.trans (by linarith)))
      (by positivity) (by positivity)

#print axioms jet_bound
end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter
open scoped Topology
noncomputable section
/-- Weighted derivative convergence for all k < D. This is a distinct partial theorem. -/
theorem sequence_below_dimension (D K : ℕ) (hD : 0 < D) (η : ℝ) (hη : η < 2) :
    ∃ F : ℕ → EvenSchwartzProfile,
      (∀ n, regular D K η (F n) ∧ cutoff D (F n).1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, close (F n).1 ε) ∧
      ∀ j k : ℕ, k < D → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t, jet (F n).1 j k t < ε := by
  have step (n : ℕ) : ∃ f : EvenSchwartzProfile, (regular D K η f ∧ cutoff D f.1) ∧
      close f.1 (1/((n:ℝ)+1)) ∧ scaledBudget D (1/((n:ℝ)+1)) f.1 := by
    obtain ⟨f,hf,hi,hm,hp,hc,hk,hd,hev,ha,hshape,hb⟩ :=
      analytic_shape_cutoff D K hD η hη (1/((n:ℝ)+1)) (by positivity)
    exact ⟨⟨hf.toSchwartz,hev⟩,⟨⟨hi,hm,hp,ha,hk,hshape⟩,hd⟩,hc,hb⟩
  choose F hF using step
  have hrel : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, close (F n).1 ε := by
    intro ε he
    have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn
    exact close_mono (hF n).2.1 (le_of_lt hn)
  refine ⟨F,fun n => (hF n).1,hrel,?_⟩
  intro j k hk ε he
  obtain ⟨C,hC,hb⟩ := jet_bound j k
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [lim.eventually (gt_mem_nhds (div_pos he hC))] with n hn
  intro t
  obtain ⟨N,c,s,hs,ha,hf⟩ := (hF n).2.2
  rw [hf]
  exact lt_of_le_of_lt (hb D hk c s hs t) ((lt_div_iff₀ hC).mp (ha.trans hn))

#print axioms sequence_below_dimension
end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open Filter MeasureTheory
open scoped SchwartzMap Topology
noncomputable section

/-- Squared radius R = n², width n^(-a). Both a = 8 and a = 16 are allowed. -/
def tailArg (a : ℕ) (n t : ℝ) := n^a * (t^2 - n^2)
def tailAtom (a : ℕ) (h : 𝓢(ℝ, ℝ)) (n t : ℝ) :=
  Real.exp (-n^2) * h (tailArg a n t)

/-- A polynomial loss in n is harmless even after adding arbitrary powers
of the position and of the rescaled argument. -/
theorem atom_envelope (a : ℕ) (h : 𝓢(ℝ, ℝ)) (j p q : ℕ) :
    ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n → ∀ t : ℝ,
      n^p * |t|^j * |tailArg a n t|^q * |tailAtom a h n t| ≤ C := by
  induction j generalizing p q with
  | zero =>
    obtain ⟨A,hA⟩ := bump_decay p 1 zero_lt_one
    obtain ⟨B,hB,hb⟩ := h.decay q 0
    refine ⟨A*B,fun n hn t => ?_⟩
    have hn0 : 0 ≤ n := by linarith
    have ha := hA n
    rw [abs_of_nonneg hn0, bump,neg_one_mul,abs_of_pos (Real.exp_pos _)] at ha
    have hu := hb (tailArg a n t)
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_zero,Real.norm_eq_abs] at hu
    rw [tailAtom,abs_mul,abs_of_pos (Real.exp_pos _),pow_zero, mul_one,mul_mul_mul_comm]
    exact mul_le_mul ha hu (by positivity) ((by positivity : 0 ≤ n^p * Real.exp (-n^2)).trans ha)
  | succ j ih =>
    obtain ⟨B,hB⟩ := ih (p+2) q
    obtain ⟨C,hC⟩ := ih p (q+1)
    refine ⟨B+C,fun n hn t => ?_⟩
    have hn0 : 0 ≤ n := by linarith
    have hu : |t| ≤ n^2 + |tailArg a n t| := by
      have hz : |t^2-n^2| ≤ |tailArg a n t| := by
        rw [tailArg,abs_mul,abs_of_nonneg (pow_nonneg hn0 _)]
        exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hn)
      rcases le_total |t| 1 with hl|hl
      · nlinarith [abs_nonneg (tailArg a n t)]
      · nlinarith [sq_abs t,le_abs_self (t^2-n^2)]
    have hmul := mul_le_mul_of_nonneg_left hu
      (show 0 ≤ n^p * |t|^j * |tailArg a n t|^q * |tailAtom a h n t| by positivity)
    have ht := add_le_add (hB n hn t) (hC n hn t)
    rw [pow_add n p 2, pow_succ _ q] at ht
    rw [pow_succ _ j]
    linarith only [hmul,ht]


def soft (z : ℝ) := Real.log (1+Real.exp (-2*z))
def gate (z : ℝ) := Real.exp (-2*z) / (1+Real.exp (-2*z))
def spike (z : ℝ) := gate z * (1-gate z)

theorem gate_range (z : ℝ) : 0 < gate z ∧ gate z < 1 := by
  unfold gate
  exact ⟨by positivity,(div_lt_one (by positivity)).2 (by linarith)⟩

theorem gate_le (z : ℝ) : gate z ≤ Real.exp (-2*z) := by
  unfold gate
  exact div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-2*z)])

theorem soft_range (z : ℝ) : 0 ≤ soft z ∧ soft z ≤ Real.exp (-2*z) := by
  unfold soft
  constructor
  · exact Real.log_nonneg (by linarith [Real.exp_pos (-2*z)])
  · linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+Real.exp (-2*z))]

theorem soft_deriv (z : ℝ) : HasDerivAt soft (-2*gate z) z := by
  have H := ((((hasDerivAt_id' z).const_mul (-2)).exp).const_add 1).log
    (by positivity : 1+Real.exp (-2*z) ≠ 0)
  convert H using 1 <;> first | rfl | (unfold gate; ring)

theorem gate_deriv (z : ℝ) : HasDerivAt gate (-2*spike z) z := by
  have h := ((hasDerivAt_id' z).const_mul (-2)).exp
  have H := h.div (h.const_add 1) (by positivity : 1+Real.exp (-2*z) ≠ 0)
  convert H using 1 <;> first | rfl | (unfold spike gate; field_simp; ring)

theorem soft_analytic (z : ℝ) : AnalyticAt ℝ soft z := by
  have h : AnalyticAt ℝ (fun x : ℝ => 1+Real.exp (-2*x)) z :=
    analyticAt_const.add (AnalyticAt.rexp' (analyticAt_const.mul analyticAt_id))
  exact h.log (by positivity : 0 < 1+Real.exp (-2*z))

theorem gate_analytic (z : ℝ) : AnalyticAt ℝ gate z := by
  have h : AnalyticAt ℝ (fun x : ℝ => Real.exp (-2*x)) z :=
    AnalyticAt.rexp' (analyticAt_const.mul analyticAt_id)
  exact h.div (analyticAt_const.add h) (by positivity : 1+Real.exp (-2*z) ≠ 0)

theorem spike_pos (z : ℝ) : 0 < spike z :=
  mul_pos (gate_range z).1 (sub_pos.mpr (gate_range z).2)

theorem spike_le (z : ℝ) : spike z ≤ gate z :=
  mul_le_of_le_one_right (gate_range z).1.le (by linarith [(gate_range z).1])

theorem soft_linear (z : ℝ) (hz : z ≤ 0) : soft z ≤ 1-2*z := by
  have h : 1+Real.exp (-2*z) ≤ Real.exp (1-2*z) := by
    rw [show 1-2*z = 1+(-2*z) by ring,Real.exp_add]
    nlinarith [Real.add_one_le_exp 1, Real.one_le_exp_iff.mpr (by linarith : 0 ≤ -2*z)]
  exact (Real.log_le_iff_le_exp (by positivity : 0 < 1+Real.exp (-2*z))).2 h

def softAtom (f : ℝ → ℝ) (n t : ℝ) := Real.exp (-n^2)*f (tailArg 12 n t)

theorem softAtom_deriv {f : ℝ → ℝ} {y n t : ℝ}
    (h : HasDerivAt f y (tailArg 12 n t)) :
    HasDerivAt (softAtom f n) (Real.exp (-n^2)*(y*(n^12*(2*t)))) t := by
  have hd : HasDerivAt (tailArg 12 n) (n^12*(2*t)) t := by
    convert (((hasDerivAt_id' t).pow 2).sub_const (n^2)).const_mul (n^12) using 1 <;>
      first | rfl | ring
  exact (h.comp t hd).const_mul _

def SoftBound (f : ℝ → ℝ) (r : ℕ) :=
  (∀ n : ℝ, 1 ≤ n → ∀ t, |f (tailArg 12 n t)| ≤ 3*n^r) ∧
    ∀ z, |f z| ≤ Real.exp (-2*z)

theorem soft_bound : SoftBound soft 14 := by
  refine ⟨?_,fun z => by rw [abs_of_nonneg (soft_range z).1]; exact (soft_range z).2⟩
  intro n hn t
  rw [abs_of_nonneg (soft_range _).1]
  have h1 : 1 ≤ n^14 := one_le_pow₀ hn
  rcases le_total (tailArg 12 n t) 0 with h|h
  · apply (soft_linear _ h).trans
    unfold tailArg
    nlinarith only [h1,mul_nonneg (show 0 ≤ n^12 by positivity) (sq_nonneg t)]
  · exact (soft_range _).2.trans ((Real.exp_le_one_iff.mpr (by linarith)).trans (by linarith))

theorem gate_bound (k : ℕ) : SoftBound (fun z => (gate z)^(k+1)) 0 := by
  have h (z : ℝ) : |gate z ^ (k+1)| ≤ gate z := by
    rw [abs_of_pos (pow_pos (gate_range z).1 _),pow_succ]
    exact mul_le_of_le_one_left (gate_range z).1.le
      (pow_le_one₀ (gate_range z).1.le (gate_range z).2.le)
  exact ⟨fun n _ t => (h _).trans (by rw [pow_zero]; linarith [(gate_range (tailArg 12 n t)).2]),
    fun z => (h z).trans (gate_le z)⟩

theorem spike_bound : SoftBound spike 0 := by
  refine ⟨fun n _ t => ?_,fun z => ?_⟩
  · rw [abs_of_pos (spike_pos _),pow_zero]
    exact (spike_le _).trans ((gate_range _).2.le.trans (by norm_num))
  · rw [abs_of_pos (spike_pos _)]
    exact (spike_le z).trans (gate_le z)

theorem SoftBound.est {f : ℝ → ℝ} {r : ℕ} (h : SoftBound f r) (n : ℝ) (hn : 1 ≤ n) (t : ℝ) :
    |softAtom f n t| ≤ 3*n^r*Real.exp (-n^2) ∧
    |softAtom f n t| ≤ 3*n^r*Real.exp (-t^2) ∧
    t^2*|softAtom f n t| ≤ 3*n^(r+2)*Real.exp (-t^2) := by
  have h0 : 0 < n := by linarith
  have h1 : 1 ≤ n^r := one_le_pow₀ hn
  have h2 : 1 ≤ n^2 := one_le_pow₀ hn
  have ha : |softAtom f n t| ≤ 3*n^r*Real.exp (-n^2) := by
    rw [softAtom,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm]
    exact mul_le_mul_of_nonneg_right (h.1 n hn t) (Real.exp_pos _).le
  refine ⟨ha,?_⟩
  rw [pow_add]
  rcases le_total (t^2) (n^2) with hl|hl
  · have he := ha.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg hl)) (by positivity))
    exact ⟨he,(mul_le_mul hl he (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)⟩
  · have he : |softAtom f n t| ≤ Real.exp (-(t^2-n^2))*Real.exp (-t^2) := by
      rw [softAtom,abs_mul,abs_of_pos (Real.exp_pos _)]
      apply le_trans (mul_le_mul_of_nonneg_left (h.2 _) (Real.exp_pos _).le)
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,tailArg]
      linarith [le_mul_of_one_le_left (sub_nonneg.mpr hl) (show 1 ≤ n^12 from one_le_pow₀ hn)]
    constructor
    · exact he.trans (mul_le_mul_of_nonneg_right
        ((Real.exp_le_one_iff.mpr (by linarith)).trans (by linarith)) (Real.exp_pos _).le)
    · apply le_trans (mul_le_mul_of_nonneg_left he (sq_nonneg t))
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
      have hu : 1 ≤ Real.exp (t^2-n^2) := Real.one_le_exp_iff.mpr (by linarith)
      nlinarith only [Real.add_one_le_exp (t^2-n^2),h2,
        mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h2),
        mul_le_mul_of_nonneg_right h1 (show 0 ≤ n^2*Real.exp (t^2-n^2) by positivity),
        mul_le_mul_of_nonneg_right hu (sq_nonneg n)]

theorem SoftBound.uniform {f : ℝ → ℝ} {r : ℕ} (h : SoftBound f r) (p j : ℕ) :
    ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n → ∀ t : ℝ, n^p * |t|^j * |softAtom f n t| ≤ C := by
  obtain ⟨C,H⟩ := bump_decay (p+j+r) 1 zero_lt_one
  refine ⟨3*C,fun n hn t => ?_⟩
  have h0 : 0 ≤ n := by linarith
  obtain ⟨h1,h2,_⟩ := h.est n hn t
  rcases le_total |t| n with hl|hl
  · have ht := H n
    rw [abs_of_nonneg h0,bump,neg_one_mul,abs_of_pos (Real.exp_pos _),pow_add,pow_add] at ht
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg t) hl j) (pow_nonneg h0 p)) h1 (abs_nonneg _) (by positivity))
    linarith only [ht]
  · have ht := H t
    rw [bump,neg_one_mul,abs_of_pos (Real.exp_pos _),pow_add,pow_add] at ht
    have h3 := h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h0 hl r) (show (0:ℝ) ≤ 3 by norm_num)) (Real.exp_pos _).le)
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h0 hl p) (by positivity : 0 ≤ |t|^j)) h3 (abs_nonneg _) (by positivity))
    linarith only [ht]

#print axioms soft_bound
#print axioms SoftBound.uniform
#print axioms gate_deriv

inductive Tail : (ℝ → ℝ → ℝ) → Prop
  | softGate (k : ℕ) : Tail (softAtom (fun z => gate z ^ (k+1)))
  | softLog : Tail (softAtom soft)
  | atom (a : ℕ) (h : 𝓢(ℝ, ℝ)) : Tail (tailAtom a h)
  | add {F G} : Tail F → Tail G → Tail (fun n t => F n t + G n t)
  | scale (c : ℝ) {F} : Tail F → Tail (fun n t => c * F n t)
  | param (b : ℝ → ℝ) (r : ℕ) (hb : ∀ n : ℝ, 1 ≤ n → |b n| ≤ n^r)
      {F} : Tail F → Tail (fun n t => b n * F n t)
  | coord {F} : Tail F → Tail (fun n t => t * F n t)
  | dilate (s : ℝ) (hs : 1 ≤ s) {F} : Tail F → Tail (fun n t => F n (s*t))

variable {F : ℝ → ℝ → ℝ}

theorem Tail.smooth (hf : Tail F) (n : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (F n) := by
  induction hf with
  | softLog =>
    have hs : ContDiff ℝ (⊤ : ℕ∞) soft := contDiff_iff_contDiffAt.mpr fun x => (soft_analytic x).contDiffAt
    exact contDiff_const.mul (hs.comp (by unfold tailArg; fun_prop : ContDiff ℝ (⊤ : ℕ∞) (tailArg 12 n)))
  | softGate k =>
    have hs : ContDiff ℝ (⊤ : ℕ∞) gate := contDiff_iff_contDiffAt.mpr fun x => (gate_analytic x).contDiffAt
    exact contDiff_const.mul ((hs.comp (by unfold tailArg; fun_prop : ContDiff ℝ (⊤ : ℕ∞) (tailArg 12 n))).pow _)
  | atom a h =>
    unfold tailAtom tailArg
    exact contDiff_const.mul (h.smooth'.comp (by fun_prop))
  | add _ _ ih ig => exact ih.add ig
  | scale _ _ ih => exact contDiff_const.mul ih
  | param _ _ _ _ ih => exact contDiff_const.mul ih
  | coord _ ih => exact contDiff_id.mul ih
  | dilate s _ _ ih => exact ih.comp (contDiff_const.mul contDiff_id)

theorem Tail.derivative (hf : Tail F) : Tail (fun n => deriv (F n)) := by
  induction hf with
  | softLog =>
    have e : (fun n => deriv (softAtom soft n)) =
        fun n t => -4 * (n^12 * (t * softAtom (fun z => gate z ^ (0+1)) n t)) := by
      funext n t
      rw [(softAtom_deriv (n := n) (t := t) (soft_deriv _)).deriv,softAtom]
      ring
    rw [e]
    exact .scale _ (.param (fun n => n^12) 12
      (fun n hn => le_of_eq (abs_of_nonneg (pow_nonneg (zero_le_one.trans hn) _)))
      (.coord (.softGate 0)))
  | softGate k =>
    let A (i : ℕ) := softAtom (fun z => gate z ^ (i+1))
    have e : (fun n => deriv (A k n)) =
        fun n t => (-4 * ((k:ℝ)+1)) * (n^12 * (t * (A k n t + (-1)*A (k+1) n t))) := by
      funext n t
      have hd := softAtom_deriv (n := n) (t := t) ((gate_deriv (tailArg 12 n t)).pow (k+1))
      exact hd.deriv.trans (by simp only [A,softAtom,spike,Nat.cast_add,Nat.cast_one,
        Nat.add_sub_cancel,Pi.pow_apply,pow_succ]; ring)
    change Tail (fun n => deriv (A k n))
    rw [e]
    exact .scale _ (.param (fun n => n^12) 12
      (fun n hn => le_of_eq (abs_of_nonneg (pow_nonneg (zero_le_one.trans hn) _)))
      (.coord (.add (.softGate k) (.scale (-1) (.softGate (k+1))))))
  | atom a h =>
    let g := SchwartzMap.derivCLM ℝ ℝ h
    have e : (fun n => deriv (tailAtom a h n)) =
        fun n t => 2 * (n^a * (t * tailAtom a g n t)) := by
      funext n t
      have hd : HasDerivAt (tailArg a n) (n^a*(2*t)) t := by
        convert (((hasDerivAt_id' t).pow 2).sub_const (n^2)).const_mul (n^a) using 1 <;>
          first | rfl | ring
      have hh : HasDerivAt (tailAtom a h n)
          (Real.exp (-n^2) * (deriv h (tailArg a n t) * (n^a*(2*t)))) t :=
        ((h.hasDerivAt (tailArg a n t)).comp t hd).const_mul _
      rw [hh.deriv,tailAtom]
      dsimp [g]
      ring
    rw [e]
    exact .scale 2 (.param (fun n => n^a) a
      (fun n hn => le_of_eq (abs_of_nonneg (pow_nonneg (zero_le_one.trans hn) _)))
      (.coord (.atom a g)))
  | @add F G hf hg ih ig =>
    have e : (fun n => deriv (fun t => F n t + G n t)) =
        fun n t => deriv (F n) t + deriv (G n) t :=
      funext fun n => funext fun t =>
        ((((hf.smooth n).differentiable (by simp)) t).hasDerivAt.add
          (((hg.smooth n).differentiable (by simp)) t).hasDerivAt).deriv
    rw [e]
    exact .add ih ig
  | @scale c F hf ih =>
    have e : (fun n => deriv (fun t => c*F n t)) = fun n t => c*deriv (F n) t :=
      funext fun n => funext fun t =>
        ((((hf.smooth n).differentiable (by simp)) t).hasDerivAt.const_mul c).deriv
    rw [e]
    exact .scale c ih
  | @param b r hb F hf ih =>
    have e : (fun n => deriv (fun t => b n*F n t)) = fun n t => b n*deriv (F n) t :=
      funext fun n => funext fun t =>
        ((((hf.smooth n).differentiable (by simp)) t).hasDerivAt.const_mul (b n)).deriv
    rw [e]
    exact .param b r hb ih
  | @coord F hf ih =>
    have e : (fun n => deriv (fun t => t*F n t)) =
        fun n t => F n t + t*deriv (F n) t := by
      funext n t
      erw [((hasDerivAt_id' t).mul (((hf.smooth n).differentiable (by simp)) t).hasDerivAt).deriv,one_mul]
    rw [e]
    exact .add hf (.coord ih)
  | @dilate s hs F hf ih =>
    have e : (fun n => deriv (fun t => F n (s*t))) =
        fun n t => s * deriv (F n) (s*t) := by
      funext n t
      have hd : HasDerivAt (fun x => s*x) s t := by
        simpa using (hasDerivAt_id' t).const_mul s
      have hh : HasDerivAt (fun x => F n (s*x)) (deriv (F n) (s*t)*s) t :=
        ((((hf.smooth n).differentiable (by simp)) (s*t)).hasDerivAt.comp t hd)
      rw [hh.deriv,mul_comm]
    rw [e]
    exact .scale s (.dilate s hs ih)

theorem Tail.uniform (hf : Tail F) (p j : ℕ) :
    ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n → ∀ t : ℝ, n^p * |t|^j * |F n t| ≤ C := by
  induction hf generalizing p j with
  | softLog => exact soft_bound.uniform p j
  | softGate k => exact (gate_bound k).uniform p j
  | atom a h => simpa using atom_envelope a h j p 0
  | @add F G _ _ ih ig =>
    obtain ⟨A,hA⟩ := ih p j
    obtain ⟨B,hB⟩ := ig p j
    refine ⟨A+B,fun n hn t => ?_⟩
    have hn0 : 0 ≤ n := by linarith
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le (F n t) (G n t)) (by positivity))
    rw [mul_add]
    exact add_le_add (hA n hn t) (hB n hn t)
  | scale c _ ih =>
    obtain ⟨A,hA⟩ := ih p j
    refine ⟨|c| * A,fun n hn t => ?_⟩
    rw [abs_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hA n hn t) (abs_nonneg _)
  | @param b r hb F _ ih =>
    obtain ⟨A,hA⟩ := ih (p+r) j
    refine ⟨A,fun n hn t => ?_⟩
    have hn0 : 0 ≤ n := by linarith
    rw [abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hb n hn) (abs_nonneg _)) (by positivity))
    have h := hA n hn t
    rw [pow_add] at h
    linarith only [h]
  | coord _ ih =>
    obtain ⟨A,hA⟩ := ih p (j+1)
    refine ⟨A,fun n hn t => ?_⟩
    have h := hA n hn t
    rw [pow_succ] at h
    rw [abs_mul]
    linarith only [h]
  | dilate s hs _ ih =>
    obtain ⟨A,hA⟩ := ih p j
    refine ⟨A,fun n hn t => ?_⟩
    have hn0 : 0 ≤ n := by linarith
    have hw : |t|^j ≤ |s*t|^j := by
      rw [abs_mul,abs_of_nonneg (zero_le_one.trans hs)]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) hs) j
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
      (pow_nonneg hn0 _)) (abs_nonneg _)) (hA n hn (s*t))

theorem Tail.all_orders (hf : Tail F) (j k p : ℕ) :
    ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n → ∀ t : ℝ,
      n^p * |t|^j * |iteratedDeriv k (F n) t| ≤ C := by
  have h : Tail (fun n => iteratedDeriv k (F n)) := by
    induction k with
    | zero => simpa using hf
    | succ k ih => simp only [iteratedDeriv_succ]; exact ih.derivative
  exact h.uniform p j

def Tail.schwartz (hf : Tail F) (n : ℝ) (hn : 1 ≤ n) : 𝓢(ℝ, ℝ) where
  toFun := F n
  smooth' := hf.smooth n
  decay' := by
    intro j k
    obtain ⟨C,hC⟩ := hf.all_orders j k 0
    refine ⟨C,fun t => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,Real.norm_eq_abs]
    simpa only [pow_zero,one_mul] using hC n hn t

theorem Tail.jet_limit (hf : Tail F) (j k : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℝ in atTop, ∀ t : ℝ, jet (fun x => gaussian x + F n x) j k t < ε := by
  obtain ⟨C,hC⟩ := hf.all_orders j k 1
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (C/ε)] with n hn hn'
  intro t
  have hg : ContDiff ℝ k gaussian := gaussian_span.smooth.of_le (by simp)
  have hu : ContDiff ℝ k (F n) := (hf.smooth n).of_le (by simp)
  rw [jet,iteratedDeriv_fun_add hg.contDiffAt hu.contDiffAt,add_sub_cancel_left]
  have h := hC n hn t
  rw [pow_one, mul_assoc] at h
  apply lt_of_mul_lt_mul_left _ (zero_le_one.trans hn)
  exact h.trans_lt ((div_lt_iff₀ he).mp hn')

#print axioms Tail.all_orders
#print axioms Tail.schwartz
#print axioms Tail.jet_limit
end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter
open scoped Topology SchwartzMap
noncomputable section
variable {F : ℝ → ℝ → ℝ}

/-- Kill the kth moment by dilation. Earlier zero moments stay zero. -/
def cancelMoment (k : ℕ) (F : ℝ → ℝ → ℝ) (n t : ℝ) :=
  F n t + (-(2:ℝ)^(k+1)) * F n (2*t)

def repair (F : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => F
  | k+1 => cancelMoment k (repair F k)

theorem Tail.repair_mem (hf : Tail F) (k : ℕ) : Tail (repair F k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact .add ih (.scale _ (.dilate 2 (by norm_num) ih))

theorem moment_integrable (f : 𝓢(ℝ, ℝ)) (k : ℕ) :
    Integrable (fun x : ℝ => x^k * f x) := by
  apply (f.integrable_pow_mul volume k).mono'
  · exact ((continuous_id.pow k).mul f.continuous).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by simp [norm_mul]

theorem cancel_integral (hf : Tail F) (n : ℝ) (hn : 1 ≤ n) (j k : ℕ) :
    (∫ t : ℝ, t^j * cancelMoment k F n t) =
      (1 - (2:ℝ)^k / 2^j) * ∫ t : ℝ, t^j * F n t := by
  let g := fun t : ℝ => t^j * F n t
  have hi : Integrable g := moment_integrable (hf.schwartz n hn) j
  have hd : Integrable (fun t => g (2*t)) := by
    have H : Integrable (fun t : ℝ => t^j*F n (2*t)) :=
      moment_integrable ((hf.dilate 2 (by norm_num)).schwartz n hn) j
    simpa only [g,mul_pow,mul_assoc] using H.const_mul ((2:ℝ)^j)
  let a := -(2:ℝ)^(k+1) / 2^j
  have hfun : (fun t : ℝ => t^j*cancelMoment k F n t) =
      fun t => g t + a * g (2*t) := by
    funext t
    dsimp [g,a,cancelMoment]
    rw [mul_pow]
    field_simp
  rw [hfun,integral_add hi (hd.const_mul a),integral_const_mul,
    Measure.integral_comp_mul_left,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),smul_eq_mul]
  change (∫ t : ℝ, g t) + a * ((2:ℝ)⁻¹ * ∫ t : ℝ, g t) =
    (1 - (2:ℝ)^k / 2^j) * ∫ t : ℝ, g t
  unfold a
  rw [pow_succ]
  ring

theorem repair_zero (hf : Tail F) (n : ℝ) (hn : 1 ≤ n) (m : ℕ) :
    ∀ j < m, (∫ t : ℝ, t^j * repair F m n t) = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    rw [repair,cancel_integral (hf.repair_mem m) n hn j m]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
    · rw [ih j h,mul_zero]
    · subst j
      rw [div_self (by positivity : (2:ℝ)^m ≠ 0),sub_self,zero_mul]

def corrected (F : ℝ → ℝ → ℝ) (K : ℕ) (n t : ℝ) :=
  gaussian t + repair F (max K 2 + 1) n t

theorem corrected_moments (hf : Tail F) (K : ℕ) (n : ℝ) (hn : 1 ≤ n) :
    matchesMoments K (corrected F K n) := by
  intro j hj
  have hi : Integrable (fun t : ℝ => t^j*gaussian t) :=
    moment_integrable gaussian_span.toSchwartz j
  have hr : Integrable (fun t : ℝ => t^j*repair F (max K 2 + 1) n t) :=
    moment_integrable ((hf.repair_mem (max K 2 + 1)).schwartz n hn) j
  simp only [corrected,mul_add]
  rw [integral_add hi hr,repair_zero hf n hn _ j (Nat.lt_succ_of_le hj),add_zero]
  simp only [gaussian,← mul_div_assoc,integral_div]
  ring

theorem corrected_mass (hf : Tail F) (K : ℕ) (n : ℝ) (hn : 1 ≤ n) :
    (∫ t : ℝ, corrected F K n t) = 1 := by
  have h := corrected_moments hf K n hn 0 (Nat.zero_le _)
  have hg : (∫ t : ℝ, Real.exp (-t^2)) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1:ℝ)
  simp only [pow_zero,one_mul] at h
  rw [hg] at h
  exact h.trans (by field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne'])

theorem corrected_limit (hf : Tail F) (K j k : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℝ in atTop, ∀ t : ℝ, jet (corrected F K n) j k t < ε :=
  (hf.repair_mem (max K 2 + 1)).jet_limit j k ε he

theorem repair_even (he : ∀ n t : ℝ, F n (-t) = F n t) (m : ℕ) :
    ∀ n t : ℝ, repair F m n (-t) = repair F m n t := by
  induction m with
  | zero => exact he
  | succ m ih =>
    intro n t
    simp only [repair,cancelMoment,mul_neg,ih]

theorem repair_analytic (ha : ∀ n t : ℝ, AnalyticAt ℝ (F n) t) (m : ℕ) :
    ∀ n t : ℝ, AnalyticAt ℝ (repair F m n) t := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    intro n t
    exact (ih n t).add (analyticAt_const.mul
      ((ih n (2*t)).comp (analyticAt_const.mul analyticAt_id)))

def correctedProfile (hf : Tail F) (he : ∀ n t : ℝ, F n (-t) = F n t)
    (K : ℕ) (n : ℝ) (hn : 1 ≤ n) : EvenSchwartzProfile :=
  ⟨gaussian_span.toSchwartz + (hf.repair_mem (max K 2 + 1)).schwartz n hn, by
    intro t
    change corrected F K n (-t) = corrected F K n t
    simp [corrected,gaussian,repair_even he]⟩

#print axioms corrected_limit
#print axioms corrected_mass
#print axioms corrected_moments
#print axioms repair_analytic
#print axioms correctedProfile
end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open Filter MeasureTheory
open scoped SchwartzMap Topology
noncomputable section
variable {F : ℝ → ℝ → ℝ}

def relativeTail (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ n : ℝ, 1 ≤ n → ∀ t : ℝ,
    n * |F n t| ≤ B * Real.exp (-t^2)

theorem relativeTail.repair_bound (hr : relativeTail F) (m : ℕ) :
    relativeTail (repair F m) := by
  induction m with
  | zero => exact hr
  | succ m ih =>
    obtain ⟨B,hB,h⟩ := ih
    let a := -(2:ℝ)^(m+1)
    refine ⟨B + |a| * B,by positivity,fun n hn t => ?_⟩
    have hn0 := zero_le_one.trans hn
    have hs : Real.exp (-(2*t)^2) ≤ Real.exp (-t^2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
    change n * |repair F m n t + a * repair F m n (2*t)| ≤ _
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) hn0)
    rw [mul_add,abs_mul,mul_left_comm n |a|,add_mul,mul_assoc |a| B]
    exact add_le_add (h n hn t) (mul_le_mul_of_nonneg_left
      ((h n hn (2*t)).trans (mul_le_mul_of_nonneg_left hs hB.le)) (abs_nonneg _))

theorem relativeTail.limit (hr : relativeTail F) (K : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℝ in atTop, close (corrected F K n) ε := by
  obtain ⟨B,hB,h⟩ := hr.repair_bound (max K 2+1)
  have hs := Real.sqrt_pos.mpr Real.pi_pos
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (B * Real.sqrt Real.pi / ε)]
    with n hn hn'
  intro t
  rw [corrected,add_sub_cancel_left,gaussian]
  apply lt_of_mul_lt_mul_left _ (zero_le_one.trans hn)
  apply lt_of_le_of_lt (h n hn t)
  rw [← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ hs]
  have h' := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hn') (Real.exp_pos (-t^2))
  linarith only [h']

theorem relativeTail.positive (hr : relativeTail F) (K : ℕ) :
    ∀ᶠ n : ℝ in atTop, ∀ t, 0 < corrected F K n t := by
  filter_upwards [hr.limit K 1 zero_lt_one] with n hn
  intro t
  linarith [(abs_lt.mp (hn t)).1]

/-- Signed analytic shell of width n^(-a) in the squared coordinate.
The power b can be taken as 4D, giving exactly w^(D/2) at a = 8. -/
def shell (a b : ℕ) (c n t : ℝ) :=
  c * ((n^b)⁻¹ * (Real.exp (-n^2) * Real.exp (-(tailArg a n t)^2)))

theorem shell_tail (a b : ℕ) (c : ℝ) : Tail (shell a b c) := by
  have h : Tail (tailAtom a (GaussianSpan.atom 1 zero_lt_one).toSchwartz) := .atom _ _
  have h' : Tail (fun n t => Real.exp (-n^2) * Real.exp (-(tailArg a n t)^2)) := by
    have e : (fun n t => Real.exp (-n^2) * Real.exp (-(tailArg a n t)^2)) =
        tailAtom a (GaussianSpan.atom 1 zero_lt_one).toSchwartz := by
      funext n t
      change _ = Real.exp (-n^2) * bump 1 (tailArg a n t)
      rw [bump,neg_one_mul]
    rw [e]
    exact h
  apply Tail.scale c
  refine Tail.param (fun n => (n^b)⁻¹) 0 ?_ h'
  intro n hn
  have hn0 := zero_le_one.trans hn
  rw [pow_zero,abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hn)

theorem shell_relative (a b : ℕ) (hb : 1 ≤ b) (c : ℝ) : relativeTail (shell a b c) := by
  refine ⟨(|c|+1)*Real.exp 1,by positivity,fun n hn t => ?_⟩
  have hn0 : 0 < n := by linarith
  have hh : n * (n^b)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    simpa using pow_le_pow_right₀ hn hb
  have hx : -n^2 + -(tailArg a n t)^2 ≤ 1 + -t^2 := by
    have hq : (t^2-n^2)^2 ≤ (tailArg a n t)^2 := by
      rw [tailArg,mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ hn))
    nlinarith [sq_nonneg (t^2-n^2-1/2)]
  rw [shell,abs_mul,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _),abs_of_pos (by positivity : 0 < (n^b)⁻¹),
    ← Real.exp_add,mul_assoc (|c|+1),← Real.exp_add]
  have he := Real.exp_le_exp.mpr hx
  calc
    _ = (|c| * (n * (n^b)⁻¹)) * Real.exp (-n^2 + -(tailArg a n t)^2) := by ring
    _ ≤ _ := mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left hh (abs_nonneg c)])
      he (Real.exp_pos _).le (by positivity)

theorem shell_even (a b : ℕ) (c n t : ℝ) : shell a b c n (-t) = shell a b c n t := by
  simp [shell,tailArg]

theorem shell_analytic (a b : ℕ) (c n t : ℝ) : AnalyticAt ℝ (shell a b c n) t := by
  unfold shell tailArg
  apply AnalyticAt.mul analyticAt_const
  apply AnalyticAt.mul analyticAt_const
  apply AnalyticAt.mul analyticAt_const
  apply AnalyticAt.rexp'
  fun_prop

#print axioms shell_tail
#print axioms shell_relative
#print axioms relativeTail.limit
#print axioms relativeTail.positive
end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter
open scoped Topology SchwartzMap
noncomputable section
variable {F : ℝ → ℝ → ℝ}

/-- A sequence with the full approximation, exact moments and positivity,
before imposing the two global geometric constraints. -/
theorem analytic_moving_sequence (K : ℕ) (hf : Tail F) (hr : relativeTail F)
    (he : ∀ n t : ℝ, F n (-t) = F n t) (ha : ∀ n t : ℝ, AnalyticAt ℝ (F n) t) :
    ∃ (u : ℕ → ℝ) (P : ℕ → EvenSchwartzProfile),
      Tendsto u atTop atTop ∧
      (∀ i, (∀ t, (P i).1 t = corrected F K (u i) t) ∧
        Integrable (P i).1 ∧ (∫ t : ℝ, (P i).1 t) = 1 ∧ (∀ t, 0 < (P i).1 t) ∧
        (∀ t, AnalyticAt ℝ (fun x => (P i).1 x) t) ∧ matchesMoments K (P i).1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, close (P i).1 ε) ∧
      ∀ j k : ℕ, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in atTop, ∀ t, jet (P i).1 j k t < ε := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hr.positive K)
  let u (i : ℕ) := (i : ℝ) + max B 1
  have hu : Tendsto u atTop atTop :=
    tendsto_atTop_mono (f := fun i : ℕ => (i : ℝ))
      (fun i => le_add_of_nonneg_right (zero_le_one.trans (le_max_right B 1)))
      tendsto_natCast_atTop_atTop
  have hge (i : ℕ) : max B 1 ≤ u i := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h1 (i : ℕ) : 1 ≤ u i := (le_max_right _ _).trans (hge i)
  let P (i : ℕ) := correctedProfile hf he K (u i) (h1 i)
  refine ⟨u,P,hu,?_,fun ε hε => hu.eventually (hr.limit K ε hε),
    fun j k ε hε => hu.eventually (corrected_limit hf K j k ε hε)⟩
  intro i
  refine ⟨fun t => rfl, (P i).1.integrable, corrected_mass hf K _ (h1 i),
    hB _ ((le_max_left _ _).trans (hge i)), ?_, corrected_moments hf K _ (h1 i)⟩
  intro t
  have hg : AnalyticAt ℝ gaussian t := by
    unfold gaussian
    simp only [div_eq_mul_inv]
    apply AnalyticAt.mul _ analyticAt_const
    apply AnalyticAt.rexp'
    fun_prop
  exact hg.add (repair_analytic ha (max K 2+1) (u i) t)

#print axioms analytic_moving_sequence
end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter
noncomputable section

theorem repair_origin {F : ℝ → ℝ → ℝ} {n : ℝ} (h : F n 0 ≠ 0) (k : ℕ) :
    repair F k n 0 ≠ 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have hp : (1:ℝ) < 2^(k+1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)
    rw [repair,cancelMoment,mul_zero,show repair F k n 0 + -(2:ℝ)^(k+1) * repair F k n 0 =
      (1 - 2^(k+1)) * repair F k n 0 by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hp.ne) ih

theorem shell_sequence (K a b : ℕ) (hb : 1 ≤ b) (c : ℝ) (hc : c ≠ 0) :
    ∃ (u : ℕ → ℝ) (P : ℕ → EvenSchwartzProfile),
      Tendsto u atTop atTop ∧
      (∀ᶠ i in atTop, (P i).1 0 ≠ gaussian 0) ∧
      (∀ i, (∀ t, (P i).1 t = corrected (shell a b c) K (u i) t) ∧
        Integrable (P i).1 ∧ (∫ t : ℝ, (P i).1 t) = 1 ∧ (∀ t, 0 < (P i).1 t) ∧
        (∀ t, AnalyticAt ℝ (fun x => (P i).1 x) t) ∧ matchesMoments K (P i).1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, close (P i).1 ε) ∧
      ∀ j k : ℕ, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in atTop, ∀ t, jet (P i).1 j k t < ε := by
  obtain ⟨u,P,hu,hP,hR,hJ⟩ := analytic_moving_sequence K (shell_tail a b c)
    (shell_relative a b hb c) (shell_even a b c) (shell_analytic a b c)
  refine ⟨u,P,hu,?_,hP,hR,hJ⟩
  filter_upwards [hu.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  have hi' : 0 < u i := hi
  have hn : shell a b c (u i) 0 ≠ 0 := by
    unfold shell
    exact mul_ne_zero hc (by positivity)
  rw [(hP i).1 0,corrected]
  exact fun h => repair_origin hn (max K 2+1) (add_left_cancel (h.trans (add_zero _).symm))

#print axioms repair_origin
#print axioms shell_sequence
end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter
noncomputable section

theorem shell_envelope (a b j p q : ℕ) (c : ℝ) (hb : p+2*j+1 ≤ b) :
    relativeTail (fun n t => n^p * t^j * (tailArg a n t)^q * shell a b c n t) := by
  induction j generalizing p q with
  | zero =>
    obtain ⟨C,hC⟩ := bump_decay q (1/2) (by norm_num)
    refine ⟨(|c|+1) * (|C|+1) * Real.exp 1,by positivity,fun n hn t => ?_⟩
    have hn0 : 0 < n := by linarith
    have hh : n^(p+1) * (n^b)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv,div_le_one (by positivity)]
      exact pow_le_pow_right₀ hn (by omega)
    let z := tailArg a n t
    have hx : -n^2 + -z^2 ≤ -(1/2)*z^2 + (1 + -t^2) := by
      have hq : (t^2-n^2)^2 ≤ z^2 := by
        rw [show z = n^a*(t^2-n^2) by rfl,mul_pow]
        exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ hn))
      nlinarith [sq_nonneg (t^2-n^2-1)]
    have ht := hC z
    rw [bump,abs_of_pos (Real.exp_pos _)] at ht
    have he := Real.exp_le_exp.mpr hx
    rw [Real.exp_add (-(1/2)*z^2),Real.exp_add 1] at he
    simp only [shell,pow_zero,mul_one,abs_mul,abs_pow,abs_of_pos hn0,
      abs_inv,abs_of_pos (Real.exp_pos _)]
    rw [← Real.exp_add]
    calc
      _ = (|c| * (n^(p+1) * (n^b)⁻¹)) *
          (|z|^q * Real.exp (-n^2 + -z^2)) := by dsimp [z]; ring
      _ ≤ (|c|+1) * ((|C|+1) * (Real.exp 1 * Real.exp (-t^2))) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · nlinarith [mul_le_mul_of_nonneg_left hh (abs_nonneg c)]
        · apply le_trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ |z|^q))
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C] :
            |z|^q * Real.exp (-(1/2)*z^2) ≤ |C|+1) (by positivity)
      _ = _ := by ring
  | succ j ih =>
    obtain ⟨B,hB,h⟩ := ih (p+2) q (by omega)
    obtain ⟨C,hC,g⟩ := ih p (q+1) (by omega)
    refine ⟨B+C,by positivity,fun n hn t => ?_⟩
    have hn0 : 0 ≤ n := by linarith
    have hu : |t| ≤ n^2 + |tailArg a n t| := by
      have hz : |t^2-n^2| ≤ |tailArg a n t| := by
        rw [tailArg,abs_mul,abs_of_nonneg (pow_nonneg hn0 _)]
        exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hn)
      rcases le_total |t| 1 with hl|hl
      · nlinarith [abs_nonneg (tailArg a n t)]
      · nlinarith [sq_abs t,le_abs_self (t^2-n^2)]
    have hmul := mul_le_mul_of_nonneg_left hu
      (show 0 ≤ n * (n^p * |t|^j * |tailArg a n t|^q * |shell a b c n t|) by positivity)
    have ht := add_le_add (h n hn t) (g n hn t)
    simp only [abs_mul,abs_pow,abs_of_nonneg hn0,pow_add,pow_one] at ht ⊢
    linarith only [hmul,ht]

#print axioms shell_envelope
end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open Filter MeasureTheory
noncomputable section
variable {F G : ℝ → ℝ → ℝ}

theorem relativeTail.add (hf : relativeTail F) (hg : relativeTail G) :
    relativeTail (fun n t => F n t + G n t) := by
  obtain ⟨B,hB,h⟩ := hf
  obtain ⟨C,hC,g⟩ := hg
  refine ⟨B+C,by positivity,fun n hn t => ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (zero_le_one.trans hn))
  rw [mul_add,add_mul]
  exact add_le_add (h n hn t) (g n hn t)

theorem relativeTail.scale (c : ℝ) (hf : relativeTail F) :
    relativeTail (fun n t => c * F n t) := by
  obtain ⟨B,hB,h⟩ := hf
  refine ⟨(|c|+1)*B,by positivity,fun n hn t => ?_⟩
  rw [abs_mul,mul_left_comm n,mul_assoc (|c|+1)]
  exact mul_le_mul (by linarith) (h n hn t)
    (mul_nonneg (zero_le_one.trans hn) (abs_nonneg _)) (by positivity)

theorem relativeTail.twice (hf : relativeTail F) :
    relativeTail (fun n t => F n (2*t)) := by
  obtain ⟨B,hB,h⟩ := hf
  refine ⟨B,hB,fun n hn t => ?_⟩
  exact (h n hn (2*t)).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])) hB.le)

structure BendControl (F : ℝ → ℝ → ℝ) : Prop where
  base : relativeTail F
  weight : relativeTail (fun n t => t^2 * F n t)
  first : relativeTail (fun n t => t * deriv (F n) t)
  second : relativeTail (fun n t => deriv (deriv (F n)) t)

theorem cancel_deriv (hf : Tail F) (k : ℕ) (n : ℝ) :
    deriv (cancelMoment k F n) = cancelMoment (k+1) (fun m => deriv (F m)) n := by
  funext t
  have hd : HasDerivAt (fun x : ℝ => 2*x) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul 2
  have h := (hf.smooth n).differentiable (by simp)
  have h2 : HasDerivAt (fun x => F n (2*x)) (deriv (F n) (2*t)*2) t :=
    (h (2*t)).hasDerivAt.comp t hd
  have h3 := (h t).hasDerivAt.add (h2.const_mul (-(2:ℝ)^(k+1)))
  exact h3.deriv.trans (by simp only [cancelMoment,pow_succ]; ring)

theorem BendControl.cancel (hf : Tail F) (h : BendControl F) (k : ℕ) :
    BendControl (cancelMoment k F) := by
  let a := -(2:ℝ)^(k+1)
  refine ⟨h.base.add (h.base.twice.scale a),?_,?_,?_⟩
  · have e : (fun n t => t^2 * cancelMoment k F n t) =
        fun n t => t^2*F n t + (a/4)*((2*t)^2*F n (2*t)) := by
      funext n t
      dsimp [a,cancelMoment]
      ring
    rw [e]
    exact h.weight.add (h.weight.twice.scale (a/4))
  · have e : (fun n t => t * deriv (cancelMoment k F n) t) =
        fun n t => t * deriv (F n) t + a * (2*t * deriv (F n) (2*t)) := by
      funext n t
      rw [cancel_deriv hf]
      simp only [a,cancelMoment,pow_succ]
      ring
    rw [e]
    exact h.first.add (h.first.twice.scale a)
  · simp only [cancel_deriv hf,cancel_deriv hf.derivative]
    exact h.second.add (h.second.twice.scale (-(2:ℝ)^(k+1+1+1)))

theorem BendControl.repaired (hf : Tail F) (h : BendControl F) (k : ℕ) :
    BendControl (repair F k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.cancel (hf.repair_mem k) k

def shellFactor (a : ℕ) (n t : ℝ) := -4 * n^a * t * tailArg a n t

theorem shell_deriv (a b : ℕ) (c n t : ℝ) :
    HasDerivAt (shell a b c n) (shellFactor a n t * shell a b c n t) t := by
  have hd : HasDerivAt (tailArg a n) (n^a*(2*t)) t := by
    convert (((hasDerivAt_id' t).pow 2).sub_const (n^2)).const_mul (n^a) using 1 <;>
      first | rfl | ring
  have H := ((((hd.pow 2).neg.exp.const_mul (Real.exp (-n^2))).const_mul
    (n^b)⁻¹).const_mul c)
  convert H using 1 <;> first | rfl | (simp only [shell,shellFactor,Pi.neg_apply,Pi.pow_apply]; ring)

theorem shell_second (a b : ℕ) (c n t : ℝ) :
    deriv (deriv (shell a b c n)) t =
    -4 * (n^a * tailArg a n t * shell a b c n t) +
    -8 * (n^(a+a) * t^2 * shell a b c n t) +
    16 * (n^(a+a) * t^2 * (tailArg a n t)^2 * shell a b c n t) := by
  have he : deriv (shell a b c n) = fun x => shellFactor a n x * shell a b c n x :=
    funext fun x => (shell_deriv a b c n x).deriv
  have hd : HasDerivAt (tailArg a n) (n^a*(2*t)) t := by
    convert (((hasDerivAt_id' t).pow 2).sub_const (n^2)).const_mul (n^a) using 1 <;>
      first | rfl | ring
  have h := ((((hasDerivAt_id' t).const_mul (-4*n^a)).mul hd).mul (shell_deriv a b c n t))
  rw [he]
  exact h.deriv.trans (by simp only [shellFactor,pow_add,Pi.mul_apply]; ring)

theorem shell_control (a b : ℕ) (c : ℝ) (hb : a+a+5 ≤ b) :
    BendControl (shell a b c) := by
  refine ⟨shell_relative a b (by omega) c,?_,?_,?_⟩
  · simpa only [pow_zero,one_mul,mul_one] using shell_envelope a b 2 0 0 c (by omega)
  · have e : (fun n t => t * deriv (shell a b c n) t) =
        fun n t => -4 * (n^a * t^2 * (tailArg a n t)^1 * shell a b c n t) := by
      funext n t
      rw [(shell_deriv a b c n t).deriv,shellFactor]
      ring
    rw [e]
    exact (shell_envelope a b 2 a 1 c (by omega)).scale (-4)
  · simp only [shell_second]
    simpa only [pow_zero,one_mul,mul_one,pow_one] using
      ((((shell_envelope a b 0 a 1 c (by omega)).scale (-4)).add
        ((shell_envelope a b 2 (a+a) 0 c (by omega)).scale (-8))).add
        ((shell_envelope a b 2 (a+a) 2 c (by omega)).scale 16))

#print axioms shell_control
#print axioms BendControl.repaired
end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open Filter MeasureTheory
noncomputable section
variable {F : ℝ → ℝ → ℝ}

def drift (f : ℝ → ℝ) (t : ℝ) :=
  deriv (deriv f) t + 4*(t*deriv f t) + 2*f t + 4*(t^2*f t)

theorem BendControl.drift_bound (h : BendControl F) :
    relativeTail (fun n => drift (F n)) :=
  ((h.second.add (h.first.scale 4)).add (h.base.scale 2)).add (h.weight.scale 4)

theorem drift_gaussian (t : ℝ) : drift gaussian t = 0 := by
  let c := (Real.sqrt Real.pi)⁻¹
  have e : gaussian = fun x => c * bump 1 x := by
    funext x
    rw [gaussian,bump,neg_one_mul,div_eq_inv_mul]
  have e' : deriv gaussian = fun x => c * slope 1 x := by
    rw [e]
    exact funext fun x => ((bump_deriv 1 x).const_mul c).deriv
  rw [drift,e',((slope_deriv 1 t).const_mul c).deriv,e]
  simp only [slope,bend]
  ring

theorem drift_add (hf : Tail F) (n t : ℝ) :
    drift (fun x => gaussian x + F n x) t = drift (F n) t := by
  have hg := gaussian_span.smooth.differentiable (by simp)
  have hu := (hf.smooth n).differentiable (by simp)
  have hg' := (contDiff_infty_iff_deriv.mp gaussian_span.smooth).2.differentiable (by simp)
  have hu' := (contDiff_infty_iff_deriv.mp (hf.smooth n)).2.differentiable (by simp)
  have e : deriv (fun x => gaussian x + F n x) =
      fun x => deriv gaussian x + deriv (F n) x :=
    funext fun x => ((hg x).hasDerivAt.add (hu x).hasDerivAt).deriv
  have h := drift_gaussian t
  unfold drift at *
  erw [e,((hg' t).hasDerivAt.add (hu' t).hasDerivAt).deriv]
  linarith only [h]

theorem drift_shape {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hp : ∀ t, 0 < f t) (η t : ℝ)
    (hb : drift f t ≤ (2-η)*f t) :
    deriv (deriv (fun x => Real.log (f x))) t ≤ -η := by
  have e : deriv (fun x => Real.log (f x)) = fun x => deriv f x / f x :=
    funext fun x => ((hf x).hasDerivAt.log (hp x).ne').deriv
  erw [e,((hf' t).hasDerivAt.div (hf t).hasDerivAt (hp t).ne').deriv,
    div_le_iff₀ (sq_pos_of_pos (hp t))]
  unfold drift at hb
  nlinarith only [mul_le_mul_of_nonneg_right hb (hp t).le,
    sq_nonneg (deriv f t + 2*t*f t)]

theorem BendControl.eventual_shape (hf : Tail F) (h : BendControl F)
    (K D : ℕ) (η : ℝ) (hη : η < 2) :
    ∀ᶠ n : ℝ in atTop, shape D η (corrected F K n) := by
  let G := repair F (max K 2+1)
  have hg : Tail G := hf.repair_mem _
  obtain ⟨B,hB,H⟩ := (h.repaired hf (max K 2+1)).drift_bound
  have hs := Real.sqrt_pos.mpr Real.pi_pos
  have he : 0 < (2-η)/2 := by linarith
  filter_upwards [h.base.limit K (1/2) (by norm_num), h.base.positive K,
    eventually_ge_atTop (1:ℝ),eventually_gt_atTop (B * Real.sqrt Real.pi / ((2-η)/2))]
    with n hn hp hn1 hn2
  intro _ t
  have hd : ContDiff ℝ (⊤ : ℕ∞) (corrected F K n) := gaussian_span.smooth.add (hg.smooth n)
  apply drift_shape (hd.differentiable (by simp))
    ((contDiff_infty_iff_deriv.mp hd).2.differentiable (by simp)) hp
  change drift (fun x => gaussian x + G n x) t ≤ _
  rw [drift_add hg]
  have h1 : gaussian t / 2 ≤ corrected F K n t := by
    linarith [(abs_lt.mp (hn t)).1]
  have h2 : |drift (G n) t| < (2-η)/2 * gaussian t := by
    apply lt_of_mul_lt_mul_left _ (zero_le_one.trans hn1)
    apply lt_of_le_of_lt (H n hn1 t)
    rw [gaussian,← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ hs]
    have h' := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hn2) (Real.exp_pos (-t^2))
    linarith only [h']
  exact (le_abs_self _).trans (h2.le.trans (by
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hη.le)]))

#print axioms drift_shape
#print axioms BendControl.eventual_shape
end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open Filter MeasureTheory
noncomputable section

/-- At width n^(-12), amplitude n^(-6D) equals width^(D/2).
This proves all density and approximation clauses for D ≥ 5 or D ≤ 2.
It does not assert a spectral sign or a cutoff. -/
theorem regular_shell_sequence (D K : ℕ) (hD : 0 < D) (hd : D ≤ 2 ∨ 5 ≤ D)
    (η : ℝ) (hη : η < 2) (c : ℝ) (hc : c ≠ 0) :
    ∃ (u : ℕ → ℝ) (P : ℕ → EvenSchwartzProfile),
      Tendsto u atTop atTop ∧
      (∀ i, (∀ t, (P i).1 t = corrected (shell 12 (6*D) c) K (u i) t) ∧
        (P i).1 0 ≠ gaussian 0 ∧ regular D K η (P i)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, close (P i).1 ε) ∧
      ∀ j k : ℕ, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in atTop, ∀ t, jet (P i).1 j k t < ε := by
  obtain ⟨u,P,hu,hn,hP,hR,hJ⟩ := shell_sequence K 12 (6*D) (by omega) c hc
  have hs : ∀ᶠ i in atTop, shape D η (corrected (shell 12 (6*D) c) K (u i)) := by
    rcases hd with h|h
    · exact Eventually.of_forall fun i h3 => by omega
    · exact hu.eventually ((shell_control 12 (6*D) c (by omega)).eventual_shape
        (shell_tail 12 (6*D) c) K D η hη)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hn.and hs)
  have ht : Tendsto (fun i : ℕ => i+N) atTop atTop :=
    tendsto_atTop_mono (f := fun i : ℕ => i) (fun i => Nat.le_add_right i N) tendsto_id
  refine ⟨fun i => u (i+N),fun i => P (i+N),hu.comp ht,?_,
    fun ε hε => ht.eventually (hR ε hε),fun j k ε hε => ht.eventually (hJ j k ε hε)⟩
  intro i
  obtain ⟨hne,hshape⟩ := hN (i+N) (Nat.le_add_left N i)
  obtain ⟨e,hi,hm,hp,ha,hk⟩ := hP (i+N)
  refine ⟨e,hne,hi,hm,hp,ha,hk,?_⟩
  rw [show (⇑(P (i+N)).1 : ℝ → ℝ) = corrected (shell 12 (6*D) c) K (u (i+N)) from funext e]
  exact hshape

#print axioms regular_shell_sequence
end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open Set Filter MeasureTheory
open scoped SchwartzMap
noncomputable section

def rowRepair (m : ℕ) (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => g
  | k+1 => fun x => rowRepair m g k x +
      (-(2:ℝ)^(k+1) * 4^m) * rowRepair m g k (4*x)

theorem rowRepair_deriv {g h : ℝ → ℝ} (m k : ℕ)
    (hd : ∀ x, HasDerivAt g (h x) x) (x : ℝ) :
    HasDerivAt (rowRepair m g k) (rowRepair (m+1) h k x) x := by
  induction k generalizing x with
  | zero => exact hd x
  | succ k ih =>
    have h4 : HasDerivAt (fun y : ℝ => 4*y) 4 x := by
      simpa using (hasDerivAt_id' x).const_mul 4
    have H := (ih x).add (((ih (4*x)).comp x h4).const_mul (-(2:ℝ)^(k+1)*4^m))
    rw [rowRepair,rowRepair]
    convert H using 1 <;> first | rfl | (simp only [pow_succ]; ring)

theorem rowRepair_zero {F : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (n : ℝ)
    (h : ∀ t, F n t = g (t^2)) (k : ℕ) (t : ℝ) :
    repair F k n t = rowRepair 0 g k (t^2) := by
  induction k generalizing t with
  | zero => exact h t
  | succ k ih =>
    rw [repair,cancelMoment,rowRepair,ih,ih,pow_zero,mul_one,show (2*t)^2 = 4*t^2 by ring]

def shellRow (a b : ℕ) (c n : ℝ) (m : ℕ) (x : ℝ) :=
  c * ((n^b)⁻¹ * (Real.exp (-n^2) *
    ((n^a)^m * iteratedDeriv m (bump 1) (n^a * (x - n^2)))))

theorem shellRow_deriv (a b : ℕ) (c n : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (shellRow a b c n m) (shellRow a b c n (m+1) x) x := by
  have hd : HasDerivAt (fun y => n^a*(y-n^2)) (n^a) x := by
    simpa using ((hasDerivAt_id' x).sub_const (n^2)).const_mul (n^a)
  have hs := (GaussianSpan.atom 1 zero_lt_one).smooth
  have hall (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv j (bump 1)) := by
    induction j with
    | zero => simpa using hs
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.mp ih).2
  have H := ((hall m).differentiable (by simp)
    (n^a*(x-n^2))).hasDerivAt.comp x hd
  have H' := (((H.const_mul ((n^a)^m)).const_mul (Real.exp (-n^2))).const_mul (n^b)⁻¹).const_mul c
  convert H' using 1 <;> first | rfl | (simp only [shellRow,iteratedDeriv_succ,pow_succ]; ring)

def fullRow (a b K : ℕ) (c n : ℝ) (m : ℕ) (x : ℝ) :=
  (-1:ℝ)^m * (Real.exp (-x) / Real.sqrt Real.pi) +
    rowRepair m (shellRow a b c n m) (max K 2+1) x

theorem fullRow_deriv (a b K : ℕ) (c n : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fullRow a b K c n m) (fullRow a b K c n (m+1) x) x := by
  have H := ((((hasDerivAt_id' x).neg.exp).div_const (Real.sqrt Real.pi)).const_mul
    ((-1:ℝ)^m)).add (rowRepair_deriv m (max K 2+1) (shellRow_deriv a b c n m) x)
  convert H using 1 <;> first | rfl | (simp only [fullRow,pow_succ,Pi.neg_apply]; ring)

theorem shell_radial_rows (a b K : ℕ) (c n : ℝ) (P : EvenSchwartzProfile)
    (hp : ∀ t, P.1 t = corrected (shell a b c) K n t) (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (evenRadialIterate P m).1 (Real.sqrt x) = fullRow a b K c n m x := by
  induction m generalizing x with
  | zero =>
    have h (t : ℝ) : shell a b c n t = shellRow a b c n 0 (t^2) := by
      simp [shell,shellRow,bump,tailArg]
    rw [evenRadialIterate,hp,corrected,gaussian,rowRepair_zero n h,Real.sq_sqrt hx,
      fullRow,pow_zero,one_mul]
  | succ m ih =>
    have h := evenRadialIterate_sqrt_derivative P m x hx
    have h' : HasDerivWithinAt (fullRow a b K c n m)
        ((evenRadialIterate P (m+1)).1 (Real.sqrt x)) (Ici (0:ℝ)) x :=
      h.congr (fun y hy => (ih y hy).symm) (ih x hx).symm
    have hu := uniqueDiffOn_Ici 0 x hx
    exact (h'.derivWithin hu).symm.trans
      ((fullRow_deriv a b K c n m x).hasDerivWithinAt.derivWithin hu)

def shellSpectrum (a b K : ℕ) (c n : ℝ) (d : ℕ) (x : ℝ) :=
  let S := fun (m : ℕ) (y : ℝ) => (-1:ℝ)^m * fullRow a b K c n m y
  if d % 2 = 0 then S (d/2) x else rightAbel (S (d/2+1)) x

theorem shell_spectrum_eq (a b K : ℕ) (c n : ℝ) (P : EvenSchwartzProfile)
    (hp : ∀ t, P.1 t = corrected (shell a b c) K n t) (d : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    dimensionSpectrum P d x = shellSpectrum a b K c n d x := by
  simp only [dimensionSpectrum,shellSpectrum,oddSpectrumProfile,evenSpectrumProfile]
  split
  · rw [signedRadialProfile,shell_radial_rows a b K c n P hp _ x hx]
  · unfold rightAbel
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hx' : 0 ≤ x+u := add_nonneg hx (le_of_lt (mem_Ioi.mp hu))
    simp only [signedRadialProfile,shell_radial_rows a b K c n P hp _ _ hx']

theorem shell_cutoff_iff (a b K : ℕ) (c n : ℝ) (P : EvenSchwartzProfile)
    (hp : ∀ t, P.1 t = corrected (shell a b c) K n t) (d : ℕ) :
    cutoff (d+1) P.1 ↔
    (∀ x ≥ 0, 0 ≤ shellSpectrum a b K c n d x) ∧
    ∃ x ≥ 0, shellSpectrum a b K c n (d+1) x < 0 := by
  rw [exact_iff]
  constructor
  · rintro ⟨h, x,hx,hneg⟩
    exact ⟨fun y hy => (shell_spectrum_eq a b K c n P hp d y hy) ▸ h y hy,
      x,hx,by rw [← shell_spectrum_eq a b K c n P hp _ x hx]; exact hneg⟩
  · rintro ⟨h, x,hx,hneg⟩
    exact ⟨fun y hy => by rw [shell_spectrum_eq a b K c n P hp _ y hy]; exact h y hy,
      x,hx,by rw [shell_spectrum_eq a b K c n P hp _ x hx]; exact hneg⟩

#print axioms shell_radial_rows
#print axioms shell_spectrum_eq
#print axioms shell_cutoff_iff
end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open Filter
noncomputable section

inductive UnitSpan : (ℝ → ℝ) → Prop
  | atom : UnitSpan (bump 1)
  | add {f g} : UnitSpan f → UnitSpan g → UnitSpan (fun t => f t + g t)
  | scale (a : ℝ) {f} : UnitSpan f → UnitSpan (fun t => a * f t)
  | coord {f} : UnitSpan f → UnitSpan (fun t => t * f t)

theorem UnitSpan.span {f} (h : UnitSpan f) : GaussianSpan f := by
  induction h with
  | atom => exact .atom 1 zero_lt_one
  | add _ _ ih ig => exact .add ih ig
  | scale a _ ih => exact .scale a ih
  | coord _ ih => exact .coord ih

theorem UnitSpan.diff {f} (h : UnitSpan f) : UnitSpan (deriv f) := by
  induction h with
  | atom =>
    have e : deriv (bump 1) = fun t => (-2*1)*(t*bump 1 t) := by
      funext t
      rw [(bump_deriv 1 t).deriv, slope, mul_assoc]
    rw [e]
    exact .scale _ (.coord .atom)
  | @add f g hf hg ih ig =>
    have e : deriv (fun t => f t + g t) = fun t => deriv f t + deriv g t :=
      funext fun t => (((hf.span.smooth.differentiable (by simp)) t).hasDerivAt.add
        ((hg.span.smooth.differentiable (by simp)) t).hasDerivAt).deriv
    rw [e]
    exact .add ih ig
  | @scale a f hf ih =>
    have e : deriv (fun t => a*f t) = fun t => a*deriv f t :=
      funext fun t => (((hf.span.smooth.differentiable (by simp)) t).hasDerivAt.const_mul a).deriv
    rw [e]
    exact .scale a ih
  | @coord f hf ih =>
    have e : deriv (fun t => t*f t) = fun t => f t + t*deriv f t := by
      funext t
      erw [((hasDerivAt_id' t).mul ((hf.span.smooth.differentiable (by simp)) t).hasDerivAt).deriv,one_mul]
    rw [e]
    exact .add hf (.coord ih)


theorem UnitSpan.rows {f} (h : UnitSpan f) (a b p : ℕ) (c : ℝ) (hb : p+1 ≤ b) (q : ℕ) :
    relativeTail (fun n t => c * ((n^b)⁻¹ * (Real.exp (-n^2) *
      (n^p * ((tailArg a n t)^q * f (tailArg a n t)))))) := by
  induction h generalizing q with
  | atom =>
    have e := shell_envelope a b 0 p q c (by omega)
    simp only [shell,bump,neg_one_mul,pow_zero] at e ⊢
    convert e using 1
    funext n t
    ring
  | @add f g _ _ ih ig =>
    convert (ih q).add (ig q) using 1
    funext n t
    ring
  | @scale d f _ ih =>
    convert (ih q).scale d using 1
    funext n t
    ring
  | @coord f _ ih =>
    convert ih (q+1) using 1
    funext n t
    ring

theorem integer_bound (a b m : ℕ) (c : ℝ) (hb : a*m+1 ≤ b) (k : ℕ) :
    relativeTail (fun n t => rowRepair m (shellRow a b c n m) k (t^2)) := by
  induction k with
  | zero =>
    have hm : UnitSpan (iteratedDeriv m (bump 1)) := by
      clear hb
      induction m with
      | zero => simpa using UnitSpan.atom
      | succ j ih => rw [iteratedDeriv_succ]; exact ih.diff
    simpa only [rowRepair,shellRow,pow_mul,tailArg,pow_zero,one_mul] using
      hm.rows a b (a*m) c hb 0
  | succ k ih =>
    simp only [rowRepair]
    have h := ih.add (ih.twice.scale (-(2:ℝ)^(k+1) * 4^m))
    simpa only [show ∀ t : ℝ, (2*t)^2 = 4*t^2 by intro t; ring] using h

theorem odd_admission (a b m K : ℕ) (c : ℝ) (hb : a*m+1 ≤ b) :
    ∀ᶠ n : ℝ in atTop, ∀ P : EvenSchwartzProfile,
      (∀ t, P.1 t = corrected (shell a b c) K n t) →
      dimensionAdmissible (radialCharacteristic P) (2*m+1) := by
  obtain ⟨B,hB,H⟩ := integer_bound a b m c hb (max K 2+1)
  have hs := Real.sqrt_pos.mpr Real.pi_pos
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (B*Real.sqrt Real.pi)]
    with n hn hn'
  intro P hP
  rw [paperIX_general_dimension]
  intro x hx
  rw [shell_spectrum_eq a b K c n P hP _ x hx]
  simp only [shellSpectrum,show 2*m%2 = 0 by omega,ite_true,show 2*m/2 = m by omega,fullRow]
  let R := rowRepair m (shellRow a b c n m) (max K 2+1) x
  have h := H n hn (Real.sqrt x)
  simp only [Real.sq_sqrt hx] at h
  have hR : |R| < Real.exp (-x) / Real.sqrt Real.pi := by
    apply lt_of_mul_lt_mul_left _ (zero_le_one.trans hn)
    apply lt_of_le_of_lt h
    rw [← mul_div_assoc,lt_div_iff₀ hs]
    linarith only [mul_lt_mul_of_pos_right hn' (Real.exp_pos (-x))]
  have he : (-1:ℝ)^m * (-1:ℝ)^m = 1 := by rw [← mul_pow]; norm_num
  rw [mul_add,← mul_assoc,he,one_mul]
  have ha : |(-1:ℝ)^m * R| = |R| := by simp [abs_mul]
  change 0 ≤ Real.exp (-x) / Real.sqrt Real.pi + (-1:ℝ)^m * R
  linarith [(abs_lt.mp (ha.trans_lt hR)).1]

#print axioms integer_bound
#print axioms odd_admission
end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter Set
open scoped Topology SchwartzMap
noncomputable section

def waved (f : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, |f x| ≤ B ∧ |f x| ≤ B * Real.exp (-x)

def wave (m : ℕ) := iteratedDeriv m (bump 1)

theorem wave_mem (m : ℕ) : UnitSpan (wave m) := by
  unfold wave
  induction m with
  | zero => simpa using UnitSpan.atom
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.diff

theorem wave_deriv (m : ℕ) (x : ℝ) : HasDerivAt (wave m) (wave (m+1) x) x := by
  have h := (((wave_mem m).span.smooth.differentiable (by simp)) x).hasDerivAt
  simpa only [wave,iteratedDeriv_succ] using h

theorem UnitSpan.weighted {f} (h : UnitSpan f) (j : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, |t|^j * |f t| ≤ C * Real.exp (-t) := by
  induction h generalizing j with
  | atom =>
    obtain ⟨C,hC⟩ := bump_decay j (1/2) (by norm_num)
    refine ⟨C*Real.exp 1,fun t => ?_⟩
    have E := Real.exp_le_exp.mpr (show -t^2 ≤ -(1/2)*t^2+(1 + -t) by
      nlinarith [sq_nonneg (t-1)])
    rw [Real.exp_add, Real.exp_add 1] at E
    rw [bump,neg_one_mul,abs_of_pos (Real.exp_pos _)]
    apply le_trans (mul_le_mul_of_nonneg_left E (by positivity : 0 ≤ |t|^j))
    rw [← mul_assoc, mul_assoc C]
    have ht := hC t
    rw [bump,abs_of_pos (Real.exp_pos _)] at ht
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  | @add f g _ _ ih ig =>
    obtain ⟨C,hC⟩ := ih j
    obtain ⟨B,hB⟩ := ig j
    refine ⟨C+B, fun t => ?_⟩
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le (f t) (g t)) (pow_nonneg (abs_nonneg t) j))
    rw [mul_add,add_mul]
    exact add_le_add (hC t) (hB t)
  | scale a _ ih =>
    obtain ⟨C,hC⟩ := ih j
    refine ⟨|a| * C, fun t => ?_⟩
    rw [abs_mul,mul_left_comm,mul_assoc |a| C]
    exact mul_le_mul_of_nonneg_left (hC t) (abs_nonneg a)
  | coord _ ih =>
    obtain ⟨C,hC⟩ := ih (j+1)
    refine ⟨C, fun t => ?_⟩
    rw [abs_mul,← mul_assoc,← pow_succ]
    exact hC t

theorem wave_bound (m : ℕ) : waved (wave m) := by
  obtain ⟨B,hB⟩ := (wave_mem m).span.decay 0
  obtain ⟨C,hC⟩ := (wave_mem m).weighted 0
  simp only [pow_zero,one_mul] at hB hC
  refine ⟨|B|+|C|+1,by positivity,fun t => ⟨(hB t).trans ?_,(hC t).trans ?_⟩⟩
  · linarith [le_abs_self B,abs_nonneg C]
  · exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C,abs_nonneg B]) (Real.exp_pos _).le

theorem wave_primitive (m : ℕ) (x : ℝ) :
    rightPrimitive (wave (m+1)) x = -wave m x := by
  have hi : Integrable (wave (m+1)) := (wave_mem (m+1)).span.toSchwartz.integrable
  have hl : Tendsto (wave m) atTop (𝓝 0) := by
    obtain ⟨B,_,h⟩ := wave_bound m
    have hz := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul B
    rw [mul_zero] at hz
    exact squeeze_zero_norm (fun t => by rw [Real.norm_eq_abs]; exact (h t).2) hz
  have H := improper_signed_derivative (wave m) (wave (m+1)) x
    ((wave_deriv m x).continuousAt.continuousWithinAt)
    (fun t _ => wave_deriv m t) hi.integrableOn hl
  rw [integral_neg] at H
  exact neg_eq_iff_eq_neg.mp H

theorem wave_nonzero (m : ℕ) : ∃ x : ℝ, 0 ≤ x ∧ wave m x ≠ 0 := by
  induction m with
  | zero => exact ⟨0,le_rfl,by simp [wave,bump]⟩
  | succ m ih =>
    obtain ⟨x,hx,h⟩ := ih
    by_contra! hf
    have he : rightPrimitive (wave (m+1)) x = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact hf y (hx.trans (le_of_lt hy))
    rw [wave_primitive,neg_eq_zero] at he
    exact h he

theorem abel_wave_nonzero (m : ℕ) : ∃ x : ℝ, 0 ≤ x ∧ rightAbel (wave (m+1)) x ≠ 0 := by
  obtain ⟨x,hx,h⟩ := wave_nonzero m
  by_contra! hf
  have he : rightAbel (rightAbel (wave (m+1))) x = 0 := by
    unfold rightAbel
    apply div_eq_zero_iff.mpr
    left
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact div_eq_zero_iff.mpr (Or.inl (hf (x+y) (add_nonneg hx (le_of_lt hy))))
  have hh : rightAbel (rightAbel (wave (m+1))) x = rightPrimitive (wave (m+1)) x :=
    schwartz_abel_square (wave_mem (m+1)).span.toSchwartz x
  rw [hh,wave_primitive,neg_eq_zero] at he
  exact h he

#print axioms wave_bound
#print axioms abel_wave_nonzero

end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter Set
open scoped Topology SchwartzMap
noncomputable section

theorem expSqInt : Integrable (fun t : ℝ => Real.exp (-t^2)) := by
  rw [show (fun t : ℝ => Real.exp (-t^2)) = bump 1 by funext t; rw [bump,neg_one_mul]]
  exact (GaussianSpan.atom 1 zero_lt_one).toSchwartz.integrable

theorem abel_bound {f : ℝ → ℝ} (hf : waved f) (hi : Integrable f) (hc : Continuous f) :
    waved (rightAbel f) := by
  obtain ⟨B,hB,H⟩ := hf
  let I := ∫ t : ℝ, |f t|
  let J := ∫ r in Ioi (0:ℝ), Real.exp (-r^2)
  let a := 2 / Real.sqrt Real.pi
  have ha : 0 < a := by unfold a; positivity
  have hu (x : ℝ) : Integrable (fun r : ℝ => f (x+r^2)) := by
    apply (expSqInt.const_mul (B * Real.exp (-x))).mono'
    · exact (hc.comp (by fun_prop : Continuous (fun r : ℝ => x+r^2))).aestronglyMeasurable
    · exact Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs,mul_assoc,← Real.exp_add,← neg_add]
        exact (H _).2
  have hj : IntegrableOn (fun r : ℝ => Real.exp (-r^2)) (Ioi (0:ℝ)) := expSqInt.integrableOn
  have hg (x : ℝ) :
      |rightAbel f x| ≤ a * (B * Real.exp 1 * J + (1/2)*I) := by
    have h1 := hj.integrable.const_mul (B * Real.exp 1)
    have h2 := radial_weight_integrable (fun y => |f y|) x
      (hi.abs.comp_add_left x).integrableOn
    have h3 : (∫ r in Ioi (0:ℝ), |f (x+r^2)|) ≤
        ∫ r in Ioi (0:ℝ), B * Real.exp 1 * Real.exp (-r^2) + r * |f (x+r^2)| := by
      apply integral_mono_ae (hu x).abs.integrableOn (h1.add h2)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      rcases le_total 1 r with h|h
      · exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_left (abs_nonneg _) h)
      · apply le_add_of_le_of_nonneg _ (by positivity)
        change _ ≤ B * Real.exp 1 * Real.exp (-r^2)
        rw [mul_assoc,← Real.exp_add]
        exact (H _).1.trans (le_mul_of_one_le_right hB.le
          (Real.one_le_exp_iff.mpr (by nlinarith)))
    have h4 : (∫ u in Ioi (0:ℝ), |f (x+u)|) ≤ I := by
      unfold I
      rw [← integral_add_left_eq_self (fun v => |f v|) x]
      exact setIntegral_le_integral (hi.abs.comp_add_left x) (Eventually.of_forall fun _ => abs_nonneg _)
    rw [integral_add h1 h2,integral_const_mul,
      radial_square_weight (fun v => |f v|) x] at h3
    rw [rightAbel_quadrature,abs_mul,abs_of_pos ha]
    apply mul_le_mul_of_nonneg_left _ ha.le
    have ht := norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0:ℝ)))
      (fun r : ℝ => f (x+r^2))
    simp only [Real.norm_eq_abs] at ht
    exact ht.trans (h3.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
  have he (x : ℝ) : |rightAbel f x| ≤ (a*B*J) * Real.exp (-x) := by
    rw [rightAbel_quadrature,abs_mul,abs_of_pos ha]
    have ht := norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0:ℝ)))
      (fun r : ℝ => f (x+r^2))
    simp only [Real.norm_eq_abs] at ht
    have hh : (∫ r in Ioi (0:ℝ), |f (x+r^2)|) ≤
        ∫ r in Ioi (0:ℝ), B*Real.exp (-x)*Real.exp (-r^2) := by
      apply integral_mono (hu x).abs.integrableOn (hj.integrable.const_mul _)
      intro r
      change |f (x+r^2)| ≤ B * Real.exp (-x) * Real.exp (-r^2)
      rw [mul_assoc,← Real.exp_add,← neg_add]
      exact (H _).2
    rw [integral_const_mul] at hh
    exact (mul_le_mul_of_nonneg_left (ht.trans hh) ha.le).trans_eq (by unfold a J; ring)
  let L := a * (B * Real.exp 1 * J + (1/2)*I)
  refine ⟨|L|+|a*B*J|+1,by positivity,fun x => ⟨(hg x).trans ?_,(he x).trans ?_⟩⟩
  · change L ≤ _
    linarith [le_abs_self L,abs_nonneg (a*B*J)]
  · exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self (a*B*J),abs_nonneg L])
      (Real.exp_pos _).le

#print axioms abel_bound

end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter Set
open scoped Topology SchwartzMap
noncomputable section

def liftInt (f : ℝ → ℝ) := ∀ x : ℝ, Integrable (fun t : ℝ => f (x+t^2))
def baseRow (x : ℝ) := Real.exp (-x) / Real.sqrt Real.pi

theorem lift_wave (m : ℕ) : liftInt (wave m) := by
  obtain ⟨B,_,H⟩ := wave_bound m
  intro x
  apply (expSqInt.const_mul (B * Real.exp (-x))).mono'
  · exact ((wave_mem m).span.smooth.continuous.comp
      (by fun_prop : Continuous (fun r : ℝ => x+r^2))).aestronglyMeasurable
  · exact Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs,mul_assoc,← Real.exp_add,← neg_add]
      exact (H _).2

theorem lift_base : liftInt baseRow := by
  intro x
  simp only [baseRow,neg_add,Real.exp_add]
  exact (expSqInt.const_mul _).div_const _

theorem abel_base (x : ℝ) : rightAbel baseRow x = baseRow x := by
  rw [← radialMarginal_eq_abel,radialMarginal]
  have hg : (∫ t : ℝ, Real.exp (-t^2)) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1:ℝ)
  simp only [baseRow,neg_add,Real.exp_add,integral_div,integral_const_mul,hg]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

variable {f g : ℝ → ℝ}

theorem abel_add_scale (hf : liftInt f) (hg : liftInt g) (c x : ℝ) :
    rightAbel (fun y => f y + c*g y) x = rightAbel f x + c*rightAbel g x := by
  simp only [← radialMarginal_eq_abel,radialMarginal]
  rw [integral_add (hf x) ((hg x).const_mul c),integral_const_mul]
  ring

def stretch (s z c : ℝ) (f : ℝ → ℝ) (y : ℝ) := c*f (s^2*y+z)

theorem lift_stretch (hf : liftInt f) {s : ℝ} (hs : 0 < s) (z c : ℝ) :
    liftInt (stretch s z c f) := by
  intro x
  have e : (fun t : ℝ => stretch s z c f (x+t^2)) =
      fun t => c * f (s^2*x+z+(s*t)^2) := by
    funext t
    rw [stretch,show s^2*(x+t^2)+z = s^2*x+z+(s*t)^2 by ring]
  rw [e]
  exact ((hf (s^2*x+z)).comp_mul_left' hs.ne').const_mul c

theorem abel_stretch (f : ℝ → ℝ) {s : ℝ} (hs : 0 < s) (z c x : ℝ) :
    rightAbel (stretch s z c f) x = (c/s)*rightAbel f (s^2*x+z) := by
  rw [← radialMarginal_eq_abel,← radialMarginal_eq_abel,radialMarginal,radialMarginal]
  have e : (fun t : ℝ => stretch s z c f (x+t^2)) =
      fun t => c * (fun r => f (s^2*x+z+r^2)) (s*t) := by
    funext t
    rw [stretch,show s^2*(x+t^2)+z = s^2*x+z+(s*t)^2 by ring]
  erw [e,integral_const_mul,Measure.integral_comp_mul_left (fun r : ℝ => f (s^2*x+z+r^2)) s,abs_of_pos (inv_pos.mpr hs),smul_eq_mul]
  ring

def combo (d : ℕ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | k+1 => fun x => combo d f k x + (-(2:ℝ)^(k+1)*2^d)*combo d f k (4*x)

theorem lift_four (hf : liftInt f) : liftInt (fun x => f (4*x)) := by
  have h := lift_stretch hf (s := 2) (by norm_num) 0 1
  unfold liftInt at *
  norm_num [stretch] at h
  exact h

theorem lift_combo (hf : liftInt f) (d k : ℕ) : liftInt (combo d f k) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    intro x
    exact (ih x).add ((lift_four ih x).const_mul (-(2:ℝ)^(k+1)*2^d))

theorem abel_combo (hf : liftInt f) (d k : ℕ) :
    rightAbel (combo (d+1) f k) = combo d (rightAbel f) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    have h := lift_combo hf (d+1) k
    have hh : rightAbel (fun y => combo (d+1) f k (4*y)) x =
        (1/2)*rightAbel (combo (d+1) f k) (4*x) := by
      have e : stretch 2 0 1 (combo (d+1) f k) = fun y => combo (d+1) f k (4*y) := by
        funext y
        norm_num [stretch]
      rw [← e,abel_stretch _ (by norm_num)]
      norm_num
    rw [combo,abel_add_scale h (lift_four h),hh,ih,combo]
    ring

theorem combo_scale (d k : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    combo d (fun y => c*f y) k x = c*combo d f k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [combo,ih]; ring

#print axioms abel_combo
#print axioms abel_base

end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter Set
open scoped Topology SchwartzMap
noncomputable section

def response (d : ℕ) (z : ℝ) :=
  if d % 2 = 0 then (-1:ℝ)^(d/2)*wave (d/2) z
  else (-1:ℝ)^(d/2+1)*rightAbel (wave (d/2+1)) z

theorem response_nonzero (d : ℕ) : ∃ z : ℝ, 0 ≤ z ∧ response d z ≠ 0 := by
  by_cases h : d % 2 = 0
  · obtain ⟨x,hx,H⟩ := wave_nonzero (d/2)
    exact ⟨x,hx,by rw [response,if_pos h]; exact mul_ne_zero (by simp) H⟩
  · obtain ⟨x,hx,H⟩ := abel_wave_nonzero (d/2)
    exact ⟨x,hx,by rw [response,if_neg h]; exact mul_ne_zero (by simp) H⟩

theorem response_bound (d : ℕ) : waved (response d) := by
  by_cases h : d % 2 = 0
  · obtain ⟨B,hB,H⟩ := wave_bound (d/2)
    exact ⟨B,hB,fun x => by simpa [response,h,abs_mul] using H x⟩
  · have hs := (wave_mem (d/2+1)).span
    obtain ⟨B,hB,H⟩ := abel_bound (wave_bound (d/2+1)) hs.toSchwartz.integrable hs.smooth.continuous
    exact ⟨B,hB,fun x => by simpa [response,h,abs_mul] using H x⟩

def amp (d D : ℕ) (c n : ℝ) := c * ((n^6)^d / (n^6)^D) * Real.exp (-n^2)
def atShell (n x : ℝ) := n^12*(x-n^2)
def pulse (d D : ℕ) (c n x : ℝ) := amp d D c n * response d (atShell n x)

theorem row_combo (m k : ℕ) (f : ℝ → ℝ) :
    rowRepair m f k = combo (2*m) f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    rw [rowRepair,combo,ih,pow_mul,show (2:ℝ)^2 = 4 by norm_num]

theorem pulse_even (m D : ℕ) (c n : ℝ) :
    pulse (2*m) D c n = fun y => (-1:ℝ)^m * shellRow 12 (6*D) c n m y := by
  funext y
  simp only [pulse,amp,response,show 2*m%2=0 by omega,ite_true,
    show 2*m/2=m by omega,shellRow,wave,atShell,pow_mul,div_eq_mul_inv]
  rw [show n^12 = (n^6)^2 by ring]
  ring

theorem signed_full (m D K : ℕ) (c n : ℝ) :
    (fun y => (-1:ℝ)^m * fullRow 12 (6*D) K c n m y) =
    fun y => baseRow y + 1 * combo (2*m) (pulse (2*m) D c n) (max K 2+1) y := by
  funext y
  rw [fullRow,pulse_even,combo_scale,row_combo,one_mul,mul_add,← mul_assoc,← mul_pow]
  norm_num [baseRow]

theorem pulse_stretch (m D : ℕ) (c n : ℝ) :
    pulse (2*m) D c n =
      stretch (n^6) (-(n^12*n^2)) (amp (2*m) D c n * (-1:ℝ)^m) (wave m) := by
  funext x
  simp only [pulse,response,show 2*m%2=0 by omega,ite_true,show 2*m/2=m by omega,
    stretch,atShell,show (n^6)^2*x + -(n^12*n^2) = n^12*(x-n^2) by ring,mul_assoc]

theorem abel_pulse (m D : ℕ) (c n : ℝ) (hn : 0 < n) :
    rightAbel (pulse (2*(m+1)) D c n) = pulse (2*m+1) D c n := by
  funext x
  rw [pulse_stretch,abel_stretch _ (by positivity)]
  simp only [pulse,response,show (2*m+1)%2=1 by omega,Nat.one_ne_zero,ite_false,
    show (2*m+1)/2=m by omega,atShell,
    show (n^6)^2*x + -(n^12*n^2) = n^12*(x-n^2) by ring]
  rw [amp,amp,show 2*(m+1) = 2*m+1+1 by omega,pow_succ (n^6) (2*m+1)]
  field_simp
  <;> ring

theorem transformed_spectrum (d D K : ℕ) (c n x : ℝ) (hn : 0 < n) :
    shellSpectrum 12 (6*D) K c n d x =
      baseRow x + combo d (pulse d D c n) (max K 2+1) x := by
  rcases Nat.mod_two_eq_zero_or_one d with h|h
  · have hh := congrFun (signed_full (d/2) D K c n) x
    simp only [shellSpectrum,h,ite_true]
    simpa only [show 2*(d/2)=d by omega,one_mul] using hh
  · have hi : liftInt (pulse (2*(d/2+1)) D c n) := by
      rw [pulse_stretch]
      exact lift_stretch (lift_wave _) (by positivity) _ _
    simp only [shellSpectrum,h,Nat.one_ne_zero,ite_false]
    rw [signed_full,abel_add_scale lift_base (lift_combo hi _ _),abel_base,one_mul]
    have e := abel_combo hi (2*(d/2)+1) (max K 2+1)
    rw [show 2*(d/2)+1+1 = 2*(d/2+1) by omega,abel_pulse _ _ _ _ hn] at e
    rw [e,show 2*(d/2)+1=d by omega]

#print axioms transformed_spectrum
#print axioms response_bound
#print axioms response_nonzero

end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter Set
open scoped Topology SchwartzMap
noncomputable section

def envelope (C : ℝ) (f : ℝ → ℝ) := ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * Real.exp (-x)

theorem pulse_envelope (d : ℕ) (c : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℝ, 1 ≤ n → envelope B (pulse d d c n) := by
  obtain ⟨B,hB,H⟩ := response_bound d
  refine ⟨(|c|+1)*B,by positivity,fun n hn x _ => ?_⟩
  have hn0 : 0 < n := by linarith
  have ht : Real.exp (-n^2) * |response d (atShell n x)| ≤ B * Real.exp (-x) := by
    rcases le_total x (n^2) with h|h
    · rw [mul_comm B]
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (H _).1 (abs_nonneg _) (Real.exp_pos _).le
    · apply le_trans (mul_le_mul_of_nonneg_left (H (atShell n x)).2 (Real.exp_pos _).le)
      rw [mul_left_comm,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hB.le
      apply Real.exp_le_exp.mpr
      unfold atShell
      linarith [le_mul_of_one_le_left (sub_nonneg.mpr h) (show (1:ℝ) ≤ n^12 from one_le_pow₀ hn)]
  rw [pulse,amp,div_self (by positivity),mul_one,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),
    mul_assoc,mul_assoc]
  exact mul_le_mul (by linarith) ht (by positivity) (by positivity)

theorem combo_bounds (B : ℝ) (hB : 0 < B) (d k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℝ, envelope B f →
      envelope C (combo d f k) ∧
      ∀ x : ℝ, 0 ≤ x → |combo d f k x - f x| ≤ C * Real.exp (-(4*x)) := by
  induction k with
  | zero =>
    refine ⟨B,hB,fun f hf => ⟨hf,fun x _ => ?_⟩⟩
    rw [combo,sub_self,abs_zero]
    positivity
  | succ k ih =>
    obtain ⟨C,hC,H⟩ := ih
    let a := -(2:ℝ)^(k+1)*2^d
    refine ⟨C+|a| * C,by positivity,fun f hf => ?_⟩
    obtain ⟨h1,h2⟩ := H f hf
    have h3 (x : ℝ) (hx : 0 ≤ x) :
        |a * combo d f k (4*x)| ≤ |a| * C*Real.exp (-(4*x)) := by
      rw [abs_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1 _ (by positivity)) (abs_nonneg _)
    constructor
    · intro x hx
      rw [combo,add_mul]
      apply le_trans (abs_add_le _ _)
      exact add_le_add (h1 x hx) ((h3 x hx).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) (by positivity)))
    · intro x hx
      rw [combo,add_sub_right_comm,add_mul]
      exact (abs_add_le _ _).trans (add_le_add (h2 x hx) (h3 x hx))

theorem pulse_lower (d : ℕ) (c n : ℝ) (hn : 1 ≤ n) :
    pulse d (d+1) c n = fun x => ((n^6)⁻¹) * pulse d d c n x := by
  have h : 0 < n := by linarith
  funext x
  simp only [pulse,amp,pow_succ (n^6) d]
  field_simp
  <;> ring

theorem all_admission (d K : ℕ) (c : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ x ≥ 0, 0 ≤ shellSpectrum 12 (6*(d+1)) K c n d x := by
  obtain ⟨B,hB,H⟩ := pulse_envelope d c
  obtain ⟨C,hC,G⟩ := combo_bounds B hB d (max K 2+1)
  have hs := Real.sqrt_pos.mpr Real.pi_pos
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (C*Real.sqrt Real.pi)]
    with n hn hn'
  intro x hx
  have hp : 0 < n := by linarith
  have h6 : C*Real.sqrt Real.pi < n^6 :=
    hn'.trans_le (by simpa using pow_le_pow_right₀ hn (show 1 ≤ 6 by norm_num))
  rw [transformed_spectrum _ _ _ _ _ _ hp,pulse_lower d c n hn,combo_scale,baseRow]
  have h := (G _ (H n hn)).1 x hx
  have hu : |(n^6)⁻¹ * combo d (pulse d d c n) (max K 2+1) x| ≤
      Real.exp (-x) / Real.sqrt Real.pi := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (n^6)⁻¹),inv_mul_le_iff₀ (by positivity),
      ← mul_div_assoc,le_div_iff₀ hs]
    linarith only [mul_le_mul_of_nonneg_right h hs.le,
      mul_le_mul_of_nonneg_right h6.le (Real.exp_pos (-x)).le]
  linarith [(abs_le.mp hu).1]

#print axioms all_admission

end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter Set
open scoped Topology SchwartzMap
noncomputable section

theorem far_small (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℝ in atTop, ∀ x : ℝ, n^2 ≤ x →
      C * Real.exp (-(4*x)) < baseRow x := by
  have hs := Real.sqrt_pos.mpr Real.pi_pos
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (C*Real.sqrt Real.pi)]
    with n hn hn'
  intro x hx
  have h : C*Real.sqrt Real.pi < Real.exp (3*x) :=
    lt_of_lt_of_le (by nlinarith : C*Real.sqrt Real.pi < 3*x+1) (Real.add_one_le_exp _)
  rw [baseRow,lt_div_iff₀ hs]
  have ht := mul_lt_mul_of_pos_right h (Real.exp_pos (-(4*x)))
  rw [← Real.exp_add,show 3*x + -(4*x) = -x by ring] at ht
  linarith only [ht]

theorem all_exclusion (D K : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ n : ℝ in atTop,
      ∃ x ≥ 0, shellSpectrum 12 (6*D) K c n D x < 0 := by
  obtain ⟨z,hz,hf⟩ := response_nonzero D
  have hs := Real.sqrt_pos.mpr Real.pi_pos
  let c := (-2/Real.sqrt Real.pi) / response D z
  have hc : c ≠ 0 := div_ne_zero (div_ne_zero (by norm_num) hs.ne') hf
  obtain ⟨B,hB,H⟩ := pulse_envelope D c
  obtain ⟨C,hC,G⟩ := combo_bounds B hB D (max K 2+1)
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),far_small C hC] with n hn hn'
  have hp : 0 < n := by linarith
  let x := n^2 + z/n^12
  have hx : n^2 ≤ x := le_add_of_nonneg_right (by positivity)
  have hx0 := (sq_nonneg n).trans hx
  have harg : atShell n x = z := by
    rw [atShell,show x - n^2 = z/n^12 by dsimp [x]; ring]
    field_simp
  have hmain : pulse D D c n x = -2 * baseRow (n^2) := by
    rw [pulse,amp,harg,div_self (by positivity),mul_one,baseRow]
    unfold c
    field_simp
    <;> ring
  have hdec : baseRow x ≤ baseRow (n^2) :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hx)) hs.le
  have hr := ((G _ (H n hn)).2 x hx0).trans_lt (hn' x hx)
  refine ⟨x,hx0,?_⟩
  rw [transformed_spectrum _ _ _ _ _ _ hp]
  linarith only [(abs_lt.mp hr).2,hdec,hmain]

theorem generic_case (D K : ℕ) (hD : 0 < D) (hd : D ≤ 2 ∨ 5 ≤ D)
    (η : ℝ) (hη : η < 2) : Statement D K η := by
  cases D with
  | zero => omega
  | succ d =>
    obtain ⟨c,hc,he⟩ := all_exclusion (d+1) K
    obtain ⟨u,P,hu,hP,hR,hJ⟩ := regular_shell_sequence (d+1) K hD hd η hη c hc
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually ((all_admission d K c).and he))
    have ht : Tendsto (fun i : ℕ => i+N) atTop atTop :=
      tendsto_atTop_mono (f := fun i : ℕ => i) (fun i => Nat.le_add_right i N) tendsto_id
    refine ⟨fun i => P (i+N),?_,fun ε hε => ht.eventually (hR ε hε),
      fun j k ε hε => ht.eventually (hJ j k ε hε)⟩
    intro i
    obtain ⟨e,_,hr⟩ := hP (i+N)
    exact ⟨hr,(shell_cutoff_iff 12 (6*(d+1)) K c (u (i+N)) (P (i+N)) e d).2
      (hN (i+N) (Nat.le_add_left N i))⟩

#print axioms all_exclusion
#print axioms generic_case

end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter Set
open scoped Topology SchwartzMap
noncomputable section

theorem spike_cont : Continuous spike :=
  (show Continuous gate from continuous_iff_continuousAt.2 fun z =>
    (gate_analytic z).continuousAt).mul (continuous_const.sub
      (continuous_iff_continuousAt.2 fun z => (gate_analytic z).continuousAt))

theorem spike_decay (z : ℝ) : spike z ≤ Real.exp (-(|z|+|z|)) := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h,show -(z+z) = -2*z by ring]
    exact (spike_le z).trans (gate_le z)
  · rw [abs_of_nonpos h,show -(-z + -z) = -(-2*z) by ring,Real.exp_neg]
    apply le_trans (mul_le_mul_of_nonneg_right (gate_range z).2.le (sub_nonneg.mpr (gate_range z).2.le))
    rw [one_mul,gate,show 1 - Real.exp (-2*z)/(1+Real.exp (-2*z)) =
      (1+Real.exp (-2*z))⁻¹ by field_simp; ring]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)

theorem spike_int : Integrable spike := by
  apply integrable_inv_one_add_sq.mono' spike_cont.aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_pos (spike_pos _)]
    apply (spike_decay z).trans
    rw [Real.exp_neg,Real.exp_add]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    nlinarith [Real.add_one_le_exp |z|, abs_nonneg z, sq_abs z,Real.exp_pos |z|]

theorem gate_waved : waved gate := by
  refine ⟨1,one_pos,fun z => ?_⟩
  rw [abs_of_pos (gate_range z).1,one_mul]
  refine ⟨(gate_range z).2.le,?_⟩
  rcases le_total 0 z with h|h
  · exact (gate_le z).trans (Real.exp_le_exp.mpr (by linarith))
  · exact (gate_range z).2.le.trans (Real.one_le_exp_iff.mpr (by linarith))

theorem spike_waved : waved spike := by
  obtain ⟨B,hB,H⟩ := gate_waved
  refine ⟨B,hB,fun z => ?_⟩
  have h := H z
  rw [abs_of_pos (gate_range z).1] at h
  rw [abs_of_pos (spike_pos z)]
  exact ⟨(spike_le _).trans h.1,(spike_le _).trans h.2⟩

theorem spike_lift : liftInt spike := by
  obtain ⟨B,_,H⟩ := spike_waved
  intro x
  apply (expSqInt.const_mul (B * Real.exp (-x))).mono'
  · exact (spike_cont.comp (by fun_prop : Continuous (fun r : ℝ => x+r^2))).aestronglyMeasurable
  · exact Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs,mul_assoc,← Real.exp_add,← neg_add]
      exact (H _).2

theorem spike_abel_pos : 0 < rightAbel spike 0 := by
  rw [← radialMarginal_eq_abel,radialMarginal]
  apply div_pos _ (Real.sqrt_pos.mpr Real.pi_pos)
  exact integral_pos_of_integrable_nonneg_nonzero
    (spike_cont.comp (by fun_prop : Continuous (fun r : ℝ => 0+r^2)))
    (spike_lift 0) (fun r => (spike_pos _).le) (x := 0) (spike_pos _).ne'

def lowResponse (d : ℕ) (z : ℝ) :=
  if d = 2 then 2*gate z else if d = 3 then 4*rightAbel spike z else 4*spike z

theorem lowResponse_pos (d : ℕ) : 0 < lowResponse d 0 := by
  unfold lowResponse
  split
  · exact mul_pos (by norm_num) (gate_range _).1
  · split
    · exact mul_pos (by norm_num) spike_abel_pos
    · exact mul_pos (by norm_num) (spike_pos _)

theorem waved.mul {f : ℝ → ℝ} (h : waved f) {c : ℝ} (hc : 0 < c) :
    waved (fun z => c*f z) := by
  obtain ⟨B,hB,H⟩ := h
  refine ⟨c*B,by positivity,fun z => ?_⟩
  rw [abs_mul,abs_of_pos hc,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (H z).1 hc.le,mul_le_mul_of_nonneg_left (H z).2 hc.le⟩

theorem lowResponse_bound (d : ℕ) : waved (lowResponse d) := by
  by_cases h : d=2
  · unfold lowResponse
    simp only [h,ite_true]
    exact gate_waved.mul (by norm_num)
  by_cases k : d=3
  · unfold lowResponse
    simp only [h,k,show ¬(3:ℕ)=2 by omega,ite_false,ite_true]
    exact (abel_bound spike_waved spike_int spike_cont).mul (by norm_num)
  · unfold lowResponse
    simp only [h,k,ite_false]
    exact spike_waved.mul (by norm_num)

#print axioms lowResponse_bound
#print axioms lowResponse_pos

end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter Set
open scoped Topology SchwartzMap
noncomputable section

def lowPulse (d D : ℕ) (c n x : ℝ) :=
  amp d D c n * (if d = 0 then soft (atShell n x) else lowResponse d (atShell n x))

def lowF (D : ℕ) (c n t : ℝ) := lowPulse 0 D c n (t^2)

theorem lowF_eq (D : ℕ) (c n t : ℝ) :
    lowF D c n t = c * (((n^6)^D)⁻¹ * softAtom soft n t) := by
  simp only [lowF,lowPulse,amp,softAtom,tailArg,atShell,ite_true,pow_zero,one_div]
  ring

theorem lowF_mem (D : ℕ) (c : ℝ) : Tail (lowF D c) := by
  rw [show lowF D c = fun n t => c * (((n^6)^D)⁻¹ * softAtom soft n t) from
    funext fun n => funext (lowF_eq D c n)]
  refine .scale c (.param _ 0 ?_ .softLog)
  intro n hn
  have hn0 : 0 < n := by linarith
  rw [pow_zero,abs_of_pos (by positivity : 0 < ((n^6)^D)⁻¹)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ hn))

theorem low_even (D : ℕ) (c n t : ℝ) : lowF D c n (-t) = lowF D c n t := by
  simp [lowF]

theorem low_analytic (D : ℕ) (c n t : ℝ) : AnalyticAt ℝ (lowF D c n) t := by
  change AnalyticAt ℝ (fun y : ℝ => amp 0 D c n * soft (atShell n (y^2))) t
  apply AnalyticAt.mul analyticAt_const
  have ha : AnalyticAt ℝ (fun x : ℝ => atShell n (x^2)) t := by unfold atShell; fun_prop
  exact (soft_analytic _).comp ha

theorem amp_step (m D : ℕ) (c n : ℝ) :
    amp (m+2) D c n = amp m D c n * n^12 := by
  rw [amp,amp,pow_add]
  ring

theorem arg_der (n x : ℝ) : HasDerivAt (atShell n) (n^12) x := by
  unfold atShell
  simpa only [mul_one] using ((hasDerivAt_id' x).sub_const (n^2)).const_mul (n^12)

theorem low_der0 (D : ℕ) (c n x : ℝ) :
    HasDerivAt (lowPulse 0 D c n) (-lowPulse 2 D c n x) x := by
  have h := ((soft_deriv (atShell n x)).comp x (arg_der n x)).const_mul (amp 0 D c n)
  exact h.congr_deriv (by simp only [lowPulse,lowResponse,ite_true,show ¬(2:ℕ)=0 by omega,
    ite_false,show amp 2 D c n = amp 0 D c n * n^12 from amp_step 0 D c n]; ring)

theorem low_der2 (D : ℕ) (c n x : ℝ) :
    HasDerivAt (lowPulse 2 D c n) (-lowPulse 4 D c n x) x := by
  have h := (((gate_deriv (atShell n x)).comp x (arg_der n x)).const_mul 2).const_mul (amp 2 D c n)
  have he : amp 4 D c n = amp 2 D c n * n^12 := amp_step 2 D c n
  exact h.congr_deriv (by norm_num [lowPulse,lowResponse,he]; ring)

def lowZ (d D k : ℕ) (c n : ℝ) := combo d (lowPulse d D c n) k

theorem lowZ_step (m D k : ℕ) (c n : ℝ) (h : ∀ x, HasDerivAt (lowPulse (2*m) D c n)
    (-lowPulse (2*m+2) D c n x) x) (x : ℝ) :
    HasDerivAt (lowZ (2*m) D k c n) (-lowZ (2*m+2) D k c n x) x := by
  have H := rowRepair_deriv (h := fun y => (-1)*lowPulse (2*m+2) D c n y) m k
    (fun y => by simpa only [neg_one_mul] using h y) x
  rw [row_combo,row_combo,combo_scale,neg_one_mul] at H
  simpa only [lowZ,show 2*(m+1)=2*m+2 by omega] using H

theorem lowZ_zero (D k : ℕ) (c n t : ℝ) :
    repair (lowF D c) k n t = lowZ 0 D k c n (t^2) := by
  have h := rowRepair_zero (F := lowF D c) (g := lowPulse 0 D c n) n (fun _ => rfl) k t
  rw [row_combo] at h
  exact h

theorem base_deriv (x : ℝ) : HasDerivAt baseRow (-baseRow x) x := by
  convert ((hasDerivAt_id' x).neg.exp).div_const (Real.sqrt Real.pi) using 1 <;>
    first | rfl | (simp only [baseRow,Pi.neg_apply]; ring)

theorem low_radial_step (P : EvenSchwartzProfile) (m : ℕ) (f g : ℝ → ℝ)
    (h : ∀ x ≥ 0, signedRadialProfile P m x = baseRow x + f x)
    (hd : ∀ x, HasDerivAt f (-g x) x) (x : ℝ) (hx : 0 ≤ x) :
    signedRadialProfile P (m+1) x = baseRow x + g x := by
  have hu := uniqueDiffOn_Ici 0 x hx
  have H := (evenRadialIterate_sqrt_derivative P m x hx).const_mul ((-1:ℝ)^m)
  have H' : HasDerivWithinAt (fun y => baseRow y + f y)
      ((-1:ℝ)^m * (evenRadialIterate P (m+1)).1 (Real.sqrt x)) (Ici (0:ℝ)) x :=
    H.congr (fun y hy => (h y hy).symm) (h x hx).symm
  have H2 : HasDerivAt (fun y => baseRow y + f y) (-baseRow x + -g x) x :=
    (base_deriv x).add (hd x)
  have he := (H'.derivWithin hu).symm.trans (H2.hasDerivWithinAt.derivWithin hu)
  rw [signedRadialProfile,pow_succ]
  linarith only [he]

end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter Set
open scoped Topology SchwartzMap
noncomputable section

theorem low_stretch (D : ℕ) (c n : ℝ) :
    lowPulse 4 D c n =
      stretch (n^6) (-(n^12*n^2)) (amp 4 D c n * 4) spike := by
  funext x
  norm_num [lowPulse,lowResponse,stretch,atShell,
    show (n^6)^2*x + -(n^12*n^2) = n^12*(x-n^2) by ring,mul_assoc]

theorem low_abel (D : ℕ) (c n : ℝ) (hn : 0 < n) :
    rightAbel (lowPulse 4 D c n) = lowPulse 3 D c n := by
  funext x
  rw [low_stretch,abel_stretch _ (by positivity)]
  norm_num [lowPulse,lowResponse,atShell,
    show (n^6)^2*x + -(n^12*n^2) = n^12*(x-n^2) by ring,amp]
  field_simp
  <;> ring

def lowSpec (d D K : ℕ) (c n x : ℝ) := baseRow x + lowZ d D (max K 2+1) c n x

theorem low_spectra (D K : ℕ) (c n : ℝ) (hn : 0 < n) (P : EvenSchwartzProfile)
    (hp : ∀ t, P.1 t = corrected (lowF D c) K n t) (x : ℝ) (hx : 0 ≤ x) :
    dimensionSpectrum P 2 x = lowSpec 2 D K c n x ∧
    dimensionSpectrum P 3 x = lowSpec 3 D K c n x ∧
    dimensionSpectrum P 4 x = lowSpec 4 D K c n x := by
  let k := max K 2+1
  have h0 (y : ℝ) (hy : 0 ≤ y) : signedRadialProfile P 0 y = baseRow y + lowZ 0 D k c n y := by
    rw [signedRadialProfile,evenRadialIterate,pow_zero,one_mul,hp,corrected,
      lowZ_zero,gaussian,Real.sq_sqrt hy,baseRow]
  have h1 := low_radial_step P 0 _ (lowZ 2 D k c n) h0
    (lowZ_step 0 D k c n (low_der0 D c n))
  have h2 := low_radial_step P 1 _ (lowZ 4 D k c n) h1
    (lowZ_step 1 D k c n (low_der2 D c n))
  refine ⟨h1 x hx,?_,h2 x hx⟩
  change rightAbel (signedRadialProfile P 2) x = _
  have he : rightAbel (signedRadialProfile P 2) x =
      rightAbel (fun y => baseRow y + 1 * lowZ 4 D k c n y) x := by
    unfold rightAbel
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hx' : 0 ≤ x+u := add_nonneg hx (le_of_lt (mem_Ioi.mp hu))
    simp only [h2 _ hx',one_mul]
  have hi : liftInt (lowPulse 4 D c n) := by
    rw [low_stretch]
    exact lift_stretch spike_lift (by positivity) _ _
  have hL : liftInt (lowZ 4 D k c n) := lift_combo hi 4 k
  rw [he,abel_add_scale lift_base hL,abel_base,one_mul]
  change baseRow x + rightAbel (combo (3+1) (lowPulse 4 D c n) k) x = _
  rw [abel_combo hi,low_abel D c n hn] <;> rfl

#print axioms low_spectra

end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter Set
open scoped Topology SchwartzMap
noncomputable section
theorem lowPulse_envelope (d : ℕ) (hd : d ≠ 0) (c : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℝ, 1 ≤ n → envelope B (lowPulse d d c n) := by
  obtain ⟨B,hB,H⟩ := lowResponse_bound d
  refine ⟨(|c|+1)*B,by positivity,fun n hn x _ => ?_⟩
  have hn0 : 0 < n := by linarith
  have ht : Real.exp (-n^2) * |lowResponse d (atShell n x)| ≤ B * Real.exp (-x) := by
    rcases le_total x (n^2) with h|h
    · rw [mul_comm B]
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (H _).1 (abs_nonneg _) (Real.exp_pos _).le
    · apply le_trans (mul_le_mul_of_nonneg_left (H (atShell n x)).2 (Real.exp_pos _).le)
      rw [mul_left_comm,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hB.le
      apply Real.exp_le_exp.mpr
      unfold atShell
      linarith [le_mul_of_one_le_left (sub_nonneg.mpr h) (show (1:ℝ) ≤ n^12 from one_le_pow₀ hn)]
  rw [lowPulse,if_neg hd,amp,div_self (by positivity),mul_one,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),
    mul_assoc,mul_assoc]
  exact mul_le_mul (by linarith) ht (by positivity) (by positivity)

theorem lowPulse_lower (d : ℕ) (c n : ℝ) (hn : 1 ≤ n) :
    lowPulse d (d+1) c n = fun x => ((n^6)⁻¹) * lowPulse d d c n x := by
  have h : 0 < n := by linarith
  funext x
  simp only [lowPulse,amp,pow_succ (n^6) d]
  field_simp
  <;> ring

theorem low_admission (d K : ℕ) (hd : d ≠ 0) (c : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ x ≥ 0, 0 ≤ lowSpec d (d+1) K c n x := by
  obtain ⟨B,hB,H⟩ := lowPulse_envelope d hd c
  obtain ⟨C,hC,G⟩ := combo_bounds B hB d (max K 2+1)
  have hs := Real.sqrt_pos.mpr Real.pi_pos
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (C*Real.sqrt Real.pi)]
    with n hn hn'
  intro x hx
  have hp : 0 < n := by linarith
  have h6 : C*Real.sqrt Real.pi < n^6 :=
    hn'.trans_le (by simpa using pow_le_pow_right₀ hn (show 1 ≤ 6 by norm_num))
  rw [lowSpec,lowZ,lowPulse_lower d c n hn,combo_scale,baseRow]
  have h := (G _ (H n hn)).1 x hx
  have hu : |(n^6)⁻¹ * combo d (lowPulse d d c n) (max K 2+1) x| ≤
      Real.exp (-x) / Real.sqrt Real.pi := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (n^6)⁻¹),inv_mul_le_iff₀ (by positivity),
      ← mul_div_assoc,le_div_iff₀ hs]
    linarith only [mul_le_mul_of_nonneg_right h hs.le,
      mul_le_mul_of_nonneg_right h6.le (Real.exp_pos (-x)).le]
  linarith [(abs_le.mp hu).1]

theorem low_exclusion (D K : ℕ) (hd : D ≠ 0) :
    ∃ c : ℝ, c < 0 ∧ ∀ᶠ n : ℝ in atTop,
      ∃ x ≥ 0, lowSpec D D K c n x < 0 := by
  let z : ℝ := 0
  have hz : 0 ≤ z := le_rfl
  have hf := (lowResponse_pos D).ne'
  have hs := Real.sqrt_pos.mpr Real.pi_pos
  let c := (-2/Real.sqrt Real.pi) / lowResponse D z
  have hc : c < 0 := div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) hs) (lowResponse_pos D)
  obtain ⟨B,hB,H⟩ := lowPulse_envelope D hd c
  obtain ⟨C,hC,G⟩ := combo_bounds B hB D (max K 2+1)
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),far_small C hC] with n hn hn'
  have hp : 0 < n := by linarith
  let x := n^2 + z/n^12
  have hx : n^2 ≤ x := le_add_of_nonneg_right (by positivity)
  have hx0 := (sq_nonneg n).trans hx
  have harg : atShell n x = z := by
    rw [atShell,show x - n^2 = z/n^12 by dsimp [x]; ring]
    field_simp
  have hmain : lowPulse D D c n x = -2 * baseRow (n^2) := by
    rw [lowPulse,if_neg hd,amp,harg,div_self (by positivity),mul_one,baseRow]
    unfold c z
    field_simp
    <;> ring
  have hdec : baseRow x ≤ baseRow (n^2) :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hx)) hs.le
  have hr := ((G _ (H n hn)).2 x hx0).trans_lt (hn' x hx)
  refine ⟨x,hx0,?_⟩
  rw [lowSpec,lowZ]
  linarith only [(abs_lt.mp hr).2,hdec,hmain]


theorem low_cutoff (D K : ℕ) (hD : D = 3 ∨ D = 4) :
    ∃ c : ℝ, c < 0 ∧ ∀ᶠ n : ℝ in atTop, ∀ P : EvenSchwartzProfile,
      (∀ t, P.1 t = corrected (lowF D c) K n t) → cutoff D P.1 := by
  obtain ⟨c,hc,he⟩ := low_exclusion D K (by omega)
  refine ⟨c,hc,?_⟩
  rcases hD with rfl|rfl
  · filter_upwards [he,low_admission 2 K (by decide) c,eventually_gt_atTop (0:ℝ)] with n hn ha hp
    intro P hP
    obtain ⟨x,hx,hneg⟩ := hn
    apply (exact_iff P 2).2
    exact ⟨fun y hy => by rw [(low_spectra 3 K c n hp P hP y hy).1]; exact ha y hy,
      x,hx,by change dimensionSpectrum P 3 x < 0
              rw [(low_spectra 3 K c n hp P hP x hx).2.1]; exact hneg⟩
  · filter_upwards [he,low_admission 3 K (by decide) c,eventually_gt_atTop (0:ℝ)] with n hn ha hp
    intro P hP
    obtain ⟨x,hx,hneg⟩ := hn
    apply (exact_iff P 3).2
    exact ⟨fun y hy => by rw [(low_spectra 4 K c n hp P hP y hy).2.1]; exact ha y hy,
      x,hx,by change dimensionSpectrum P 4 x < 0
              rw [(low_spectra 4 K c n hp P hP x hx).2.2]; exact hneg⟩

#print axioms low_cutoff

end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter Set
open scoped Topology SchwartzMap
noncomputable section

def smallRow (f : ℝ → ℝ → ℝ) (j : ℕ) :=
  relativeTail (fun n t => t^j * f n (t^2))

theorem small_basic {f : ℝ → ℝ} {r : ℕ} (h : SoftBound f r) (p b : ℕ)
    (hb : p+r+3 ≤ b) (c : ℝ) (j : ℕ) (hj : j = 0 ∨ j = 2) :
    smallRow (fun n x => c*(n^p/n^b)*Real.exp (-n^2)*f (atShell n x)) j := by
  unfold smallRow
  have hh : relativeTail (fun n t => (n^p/n^b)*(t^j*softAtom f n t)) := by
    refine ⟨3,by norm_num,fun n hn t => ?_⟩
    have hn0 : 0 < n := by linarith
    have hu : |t^j*softAtom f n t| ≤ 3*n^(r+2)*Real.exp (-t^2) := by
      obtain ⟨_,h1,h2⟩ := h.est n hn t
      rcases hj with rfl|rfl
      · rw [pow_zero,one_mul]
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hn (by omega)) (by norm_num)) (Real.exp_pos _).le)
      · rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
        exact h2
    rw [abs_mul,abs_of_pos (by positivity : 0 < n^p/n^b)]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ n^p/n^b)) hn0.le)
    have he : n^(p+r+3) ≤ n^b := pow_le_pow_right₀ hn hb
    rw [pow_add,pow_add] at he
    rw [pow_add n r 2]
    field_simp
    <;> nlinarith only [he]
  convert hh.scale c using 1
  funext n t
  unfold softAtom tailArg atShell
  ring

theorem small_low0 (D : ℕ) (hD : 3 ≤ D) (c : ℝ) (j : ℕ) (hj : j = 0 ∨ j = 2) :
    smallRow (lowPulse 0 D c) j := by
  have h := small_basic soft_bound 0 (6*D) (by omega) c j hj
  unfold lowPulse amp
  simpa only [ite_true,pow_mul,pow_zero] using h

theorem small_low2 (D : ℕ) (hD : 3 ≤ D) (c : ℝ) (j : ℕ) (hj : j = 0 ∨ j = 2) :
    smallRow (lowPulse 2 D c) j := by
  have h := small_basic (gate_bound 0) 12 (6*D) (by omega) (2*c) j hj
  have e : lowPulse 2 D c = fun n x =>
      2*c*(n^12/n^(6*D))*Real.exp (-n^2)*(gate (atShell n x))^(0+1) := by
    funext n x
    norm_num [lowPulse,lowResponse,amp,pow_mul]
    ring
  rw [e]
  exact h

theorem smallRow.combo_mem {f : ℝ → ℝ → ℝ} {j : ℕ} (h : smallRow f j) (d k : ℕ) :
    smallRow (fun n => combo d (f n) k) j := by
  induction k with
  | zero => exact h
  | succ k ih =>
    unfold smallRow at ih ⊢
    let a := -(2:ℝ)^(k+1)*2^d
    convert ih.add (ih.twice.scale (a/2^j)) using 1
    funext n t
    simp only [combo,a,mul_pow,show (2:ℝ)^2 = 4 by norm_num]
    field_simp
    <;> ring

theorem smallRow.rem {f : ℝ → ℝ → ℝ}
    (h : smallRow (fun n x => f n (4*x)) 2) (d k : ℕ) :
    smallRow (fun n x => combo d (f n) k x - f n x) 2 := by
  induction k with
  | zero =>
    refine ⟨1,one_pos,fun n hn t => ?_⟩
    simp [combo,(Real.exp_pos _).le]
  | succ k ih =>
    have h4 := h.combo_mem d k
    have e (n x) : combo d (fun y => f n (4*y)) k x = combo d (f n) k (4*x) := by
      clear ih h4
      induction k generalizing x with
      | zero => rfl
      | succ k ih => simp only [combo,ih]
    unfold smallRow at ih h4 ⊢
    convert ih.add (h4.scale (-(2:ℝ)^(k+1)*2^d)) using 1
    funext n t
    simp only [combo,e]
    ring

theorem small_low4 (D : ℕ) (c : ℝ) :
    smallRow (fun n x => lowPulse 4 D c n (4*x)) 2 := by
  obtain ⟨C,H⟩ := bump_decay 27 (1/2) (by norm_num)
  have h : relativeTail (fun n t => t^2*((n^24/(n^6)^D)*softAtom spike n (2*t))) := by
    refine ⟨3*(|C|+1),by positivity,fun n hn t => ?_⟩
    have h0 : 0 < n := by linarith
    have he : t^2*|softAtom spike n (2*t)| ≤
        3*n^2*(Real.exp (-(1/2)*n^2)*Real.exp (-t^2)) := by
      obtain ⟨h1,_,h2⟩ := spike_bound.est n hn (2*t)
      rw [← Real.exp_add]
      simp only [pow_zero,mul_one,Nat.zero_add] at h1 h2
      rcases le_total (2*t^2) (n^2) with hl|hl
      · have hh := mul_le_mul (show t^2 ≤ n^2 by nlinarith) h1 (abs_nonneg _) (sq_nonneg _)
        apply hh.trans
        rw [← mul_assoc,mul_comm (n^2)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      · apply le_trans (mul_le_mul_of_nonneg_right (show t^2 ≤ (2*t)^2 by nlinarith [sq_nonneg t])
          (abs_nonneg _))
        exact h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))
    have hu : n^24/(n^6)^D ≤ n^24 :=
      div_le_self (by positivity) (one_le_pow₀ (one_le_pow₀ hn))
    have ht := H n
    rw [abs_of_pos h0,bump,abs_of_pos (Real.exp_pos _)] at ht
    rw [abs_mul,abs_of_nonneg (sq_nonneg t),abs_mul,
      abs_of_pos (by positivity : 0 < n^24/(n^6)^D),mul_left_comm (t^2)]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hu he (by positivity) (by positivity)) h0.le)
    linarith only [mul_le_mul_of_nonneg_right
      (ht.trans (show C ≤ |C|+1 by linarith [le_abs_self C])) (Real.exp_pos (-t^2)).le]
  unfold smallRow
  convert h.scale (4*c) using 1
  funext n t
  norm_num [lowPulse,lowResponse,amp,softAtom,tailArg,atShell,
    show (2*t)^2 = 4*t^2 by ring]
  ring

#print axioms small_low4
#print axioms smallRow.rem

end
end PaperIX.Theorem51

namespace PaperIX.Theorem51
open MeasureTheory Filter Set
open scoped Topology SchwartzMap
noncomputable section

def topDrift (D k : ℕ) (c n t : ℝ) :=
  4*(t^2*(lowZ 4 D k c n (t^2)-lowPulse 4 D c n (t^2))) +
  (-2)*(t^0 * lowZ 2 D k c n (t^2)) + (-8)*(t^2 * lowZ 2 D k c n (t^2)) +
  2*(t^0 * lowZ 0 D k c n (t^2)) + 4*(t^2 * lowZ 0 D k c n (t^2))

theorem topDrift_small (D k : ℕ) (hD : 3 ≤ D) (c : ℝ) : relativeTail (topDrift D k c) := by
  have h4 := (small_low4 D c).rem 4 k
  have h20 := (small_low2 D hD c 0 (Or.inl rfl)).combo_mem 2 k
  have h22 := (small_low2 D hD c 2 (Or.inr rfl)).combo_mem 2 k
  have h00 := (small_low0 D hD c 0 (Or.inl rfl)).combo_mem 0 k
  have h02 := (small_low0 D hD c 2 (Or.inr rfl)).combo_mem 0 k
  unfold smallRow at h4 h20 h22 h00 h02
  exact ((((h4.scale 4).add (h20.scale (-2))).add (h22.scale (-8))).add
    (h00.scale 2)).add (h02.scale 4)

theorem low_drift (D k : ℕ) (c n t : ℝ) (hc : c < 0) (hn : 0 < n) :
    drift (repair (lowF D c) k n) t ≤ topDrift D k c n t := by
  have hder (x : ℝ) : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    convert (hasDerivAt_id' x).pow 2 using 1 <;> first | rfl | ring
  have h1 : deriv (repair (lowF D c) k n) =
      fun x => (-lowZ 2 D k c n (x^2))*(2*x) := by
    rw [show repair (lowF D c) k n = fun x => lowZ 0 D k c n (x^2) from
      funext (lowZ_zero D k c n)]
    funext x
    exact ((lowZ_step 0 D k c n (low_der0 D c n) (x^2)).comp x (hder x)).deriv
  have h2 := (((lowZ_step 1 D k c n (low_der2 D c n) (t^2)).comp t (hder t)).neg).mul
    ((hasDerivAt_id' t).const_mul 2)
  have hs : lowPulse 4 D c n (t^2) ≤ 0 := by
    have hp := spike_pos (atShell n (t^2))
    norm_num [lowPulse,amp,lowResponse]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hc.le (by positivity)) (by positivity)) (by positivity)
  rw [drift,h1,lowZ_zero,topDrift]
  erw [h2.deriv]
  simp only [Pi.neg_apply,Function.comp_apply]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hs]

theorem low_relative (D : ℕ) (hD : 3 ≤ D) (c : ℝ) : relativeTail (lowF D c) := by
  have h := small_low0 D hD c 0 (Or.inl rfl)
  unfold smallRow at h
  unfold lowF
  simpa only [pow_zero,one_mul] using h

theorem low_shape (c : ℝ) (hc : c < 0)
    (K D : ℕ) (hD : 3 ≤ D) (η : ℝ) (hη : η < 2) :
    ∀ᶠ n : ℝ in atTop, shape D η (corrected (lowF D c) K n) := by
  have hf := lowF_mem D c
  have hr := low_relative D hD c
  let G := repair (lowF D c) (max K 2+1)
  have hg : Tail G := hf.repair_mem _
  obtain ⟨B,hB,H⟩ := topDrift_small D (max K 2+1) hD c
  have hs := Real.sqrt_pos.mpr Real.pi_pos
  have he : 0 < (2-η)/2 := by linarith
  filter_upwards [hr.limit K (1/2) (by norm_num), hr.positive K,
    eventually_ge_atTop (1:ℝ),eventually_gt_atTop (B * Real.sqrt Real.pi / ((2-η)/2))]
    with n hn hp hn1 hn2
  intro _ t
  have hd : ContDiff ℝ (⊤ : ℕ∞) (corrected (lowF D c) K n) := gaussian_span.smooth.add (hg.smooth n)
  apply drift_shape (hd.differentiable (by simp))
    ((contDiff_infty_iff_deriv.mp hd).2.differentiable (by simp)) hp
  change drift (fun x => gaussian x + G n x) t ≤ _
  rw [drift_add hg]
  have h1 : gaussian t / 2 ≤ corrected (lowF D c) K n t := by
    linarith [(abs_lt.mp (hn t)).1]
  have h2 : |topDrift D (max K 2+1) c n t| < (2-η)/2 * gaussian t := by
    apply lt_of_mul_lt_mul_left _ (zero_le_one.trans hn1)
    apply lt_of_le_of_lt (H n hn1 t)
    rw [gaussian,← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ hs]
    have h' := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hn2) (Real.exp_pos (-t^2))
    linarith only [h']
  apply le_trans (low_drift D (max K 2+1) c n t hc (by linarith))
  exact (le_abs_self _).trans (h2.le.trans (by
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hη.le)]))


theorem exceptional_case (D K : ℕ) (hd : D = 3 ∨ D = 4)
    (η : ℝ) (hη : η < 2) : Statement D K η := by
  have hD : 3 ≤ D := by omega
  obtain ⟨c,hc,he⟩ := low_cutoff D K hd
  obtain ⟨u,P,hu,hP,hR,hJ⟩ := analytic_moving_sequence K (lowF_mem D c)
    (low_relative D hD c) (low_even D c) (low_analytic D c)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually ((low_shape c hc K D hD η hη).and he))
  have ht : Tendsto (fun i : ℕ => i+N) atTop atTop :=
    tendsto_atTop_mono (f := fun i : ℕ => i) (fun i => Nat.le_add_right i N) tendsto_id
  refine ⟨fun i => P (i+N),?_,fun ε hε => ht.eventually (hR ε hε),
    fun j k ε hε => ht.eventually (hJ j k ε hε)⟩
  intro i
  obtain ⟨e,hi,hm,hp,ha,hk⟩ := hP (i+N)
  obtain ⟨hs,he'⟩ := hN (i+N) (Nat.le_add_left N i)
  refine ⟨⟨hi,hm,hp,ha,hk,?_⟩,he' (P (i+N)) e⟩
  rw [show (⇑(P (i+N)).1 : ℝ → ℝ) = corrected (lowF D c) K (u (i+N)) from funext e]
  exact hs

/-- Paper IX, Theorem 5.1. Includes dimensions one and two without curvature. -/
theorem theorem_5_1 : Theorem_5_1 := by
  intro D K hD η _ hη
  by_cases hd : D = 3 ∨ D = 4
  · exact exceptional_case D K hd η hη
  · exact generic_case D K hD (by omega) η hη

#print axioms low_shape
#print axioms exceptional_case
#print axioms theorem_5_1
#print Theorem_5_1
#print Statement
#print regular
#print cutoff
#print shape
#print close
#print jet
#print matchesMoments
#print PaperIX.dimensionAdmissible
#print PaperIX.realPositiveKernel
#print PaperIX.euclideanDistance
#print PaperIX.EvenSchwartzProfile

end
end PaperIX.Theorem51

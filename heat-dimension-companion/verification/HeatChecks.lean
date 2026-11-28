import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Polynomial Filter Set
open scoped Topology Polynomial

namespace HeatChecks

/-- Physicists' Hermite polynomials, defined by the differential recurrence. -/
def phys : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => 2 * X * phys n - (phys n).derivative

def weight (l x : ℝ) := Real.exp (-x^2 + l*x)

theorem weight_derivative (l x : ℝ) :
    HasDerivAt (weight l) ((l-2*x)*weight l x) x := by
  have h := (((hasDerivAt_id x).pow 2).neg.add ((hasDerivAt_id x).const_mul l)).exp
  convert h using 1
  simp [weight]
  ring

/-- The Rodrigues identity for the actual iterated derivative, in every order. -/
theorem rodrigues (m : ℕ) (l x : ℝ) :
    deriv^[m] (weight l) x =
      (-1:ℝ)^m * ((phys m).eval (x-l/2) * weight l x) := by
  induction m generalizing x with
  | zero => simp [phys]
  | succ m ih =>
    have hi : deriv^[m] (weight l) = fun t =>
        (-1:ℝ)^m * ((phys m).eval (t-l/2) * weight l t) := funext ih
    have ht := ((phys m).hasDerivAt (x-l/2)).comp x
        ((hasDerivAt_id x).sub_const (l/2))
    have hd := ((ht.mul (weight_derivative l x)).const_mul ((-1:ℝ)^m)).deriv
    rw [Function.iterate_succ_apply', hi]
    simp only [Pi.mul_apply, Function.comp_apply, id_eq, mul_one] at hd
    rw [hd]
    simp [phys, pow_succ]
    ring

/-- Root-to-endpoint implication. The root/sign data are explicit hypotheses. -/
theorem ray_nonneg_iff (p : ℝ → ℝ) (z left l : ℝ) (hl : left < z)
    (above : ∀ y ≥ z, 0 ≤ p y)
    (below : ∀ y, left < y → y < z → p y < 0) :
    (∀ x : ℝ, 0 ≤ x → 0 ≤ p (x-l/2)) ↔ l ≤ -2*z := by
  constructor
  · intro h
    by_contra! bad
    let y := (max left (-l/2) + z)/2
    have hmax : max left (-l/2) < z := max_lt hl (by linarith)
    have hy₁ : left < y := by dsimp [y]; linarith [le_max_left left (-l/2)]
    have hy₂ : y < z := by dsimp [y]; linarith
    have hx : 0 ≤ y+l/2 := by dsimp [y]; linarith [le_max_right left (-l/2)]
    have hp := h (y+l/2) hx
    rw [add_sub_cancel_right] at hp
    exact (not_lt_of_ge hp) (below y hy₁ hy₂)
  · intro h x hx
    apply above
    linarith

theorem moving_zero (p : ℝ → ℝ) (z l : ℝ) (hz : p z = 0)
    (hunique : ∀ y ≥ -l/2, p y = 0 → y = z) (hband : -2*z < l) :
    0 < z+l/2 ∧ ∀ x ≥ (0:ℝ), p (x-l/2) = 0 ↔ x = z+l/2 := by
  constructor
  · linarith
  · intro x hx
    constructor
    · intro h
      have := hunique (x-l/2) (by linarith) h
      linarith
    · rintro rfl
      simpa using hz

/-- Odd derivative-sign criterion specialized to the quartic. The sign facts
about the largest Hermite root are hypotheses; Fourier admissibility is external. -/
theorem quartic_sign_endpoint (m : ℕ) (z left l : ℝ) (hl : left < z)
    (above : ∀ y ≥ z, 0 ≤ (phys m).eval y)
    (below : ∀ y, left < y → y < z → (phys m).eval y < 0) :
    (∀ x : ℝ, 0 ≤ x → 0 ≤ (-1:ℝ)^m * deriv^[m] (weight l) x) ↔ l ≤ -2*z := by
  have hs : (-1:ℝ)^m * (-1:ℝ)^m = 1 := by rw [← mul_pow]; simp
  have equiv (x : ℝ) :
      0 ≤ (-1:ℝ)^m * deriv^[m] (weight l) x ↔ 0 ≤ (phys m).eval (x-l/2) := by
    rw [rodrigues, ← mul_assoc, hs, one_mul]
    exact mul_nonneg_iff_of_pos_right (Real.exp_pos _)
  simp_rw [equiv]
  exact ray_nonneg_iff _ z left l hl above below

theorem squared_radius_speed (z l : ℝ) :
    HasDerivAt (fun t : ℝ => z+t/2) (1/2) l := by
  simpa using ((hasDerivAt_id l).div_const 2).const_add z

/-- A closed example without any hypothesis about Hermite zeros. -/
theorem quartic_order_two (l : ℝ) :
    (∀ x : ℝ, 0 ≤ x → 0 ≤ (-1:ℝ)^2 * deriv^[2] (weight l) x) ↔
      l ≤ -Real.sqrt 2 := by
  let z := Real.sqrt 2 / 2
  have hz : 0 < z := by dsimp [z]; positivity
  have hz2 : z*z = 1/2 := by
    dsimp [z]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have pe (y : ℝ) : (phys 2).eval y = 4*y*y-2 := by
    simp [phys, derivative_mul]
    ring
  have hi : ∀ y ≥ z, 0 ≤ (phys 2).eval y := by
    intro y hy
    rw [pe]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y+z by linarith)]
  have lo : ∀ y, 0 < y → y < z → (phys 2).eval y < 0 := by
    intro y hy hyz
    rw [pe]
    nlinarith [mul_pos (sub_pos.mpr hyz) (show 0 < z+y by linarith)]
  rw [quartic_sign_endpoint 2 z 0 l hz hi lo]
  dsimp [z]
  constructor <;> intro h <;> linarith

/-- Compact-ball plus common-tail step in strict endpoint separation. -/
theorem positive_persists (f : ℝ × ℝ → ℝ) (l R : ℝ) (hf : Continuous f)
    (hpos : ∀ r ≥ 0, 0 < f (l,r))
    (htail : ∀ᶠ t in 𝓝 l, ∀ r ≥ R, 0 < f (t,r)) :
    ∀ᶠ t in 𝓝 l, ∀ r ≥ 0, 0 < f (t,r) := by
  have hsub : ({l} : Set ℝ) ×ˢ Icc 0 R ⊆ {p | 0 < f p} := by
    rintro ⟨t,r⟩ ⟨ht,hr⟩
    change t = l at ht
    subst t
    exact hpos r hr.1
  obtain ⟨u,v,uo,_,hu,hv,huv⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := l)) isCompact_Icc
      (isOpen_lt continuous_const hf) hsub
  filter_upwards [uo.mem_nhds (hu (mem_singleton l)), htail] with t ht hrt
  intro r hr
  by_cases h : r ≤ R
  · exact huv (show (t,r) ∈ u ×ˢ v from ⟨ht, hv ⟨hr,h⟩⟩)
  · exact hrt r (le_of_not_ge h)

/-- Logical last step after excluding a common admissible parameter. -/
theorem endpoints_escape (E : ℕ → ℝ) (hmono : Antitone E)
    (hcommon : ¬ ∃ t : ℝ, ∀ n, t ≤ E n) : Tendsto E atTop atBot := by
  rw [tendsto_atTop_atBot]
  intro t
  have hex : ∃ n, E n < t := by
    by_contra! h
    exact hcommon ⟨t,h⟩
  obtain ⟨n,hn⟩ := hex
  exact ⟨n, fun a ha => (hmono ha).trans hn.le⟩

end HeatChecks
#print axioms HeatChecks.rodrigues
#print axioms HeatChecks.ray_nonneg_iff
#print axioms HeatChecks.moving_zero
#print axioms HeatChecks.positive_persists
#print axioms HeatChecks.endpoints_escape

#print axioms HeatChecks.quartic_sign_endpoint
#print axioms HeatChecks.squared_radius_speed

#print axioms HeatChecks.quartic_order_two

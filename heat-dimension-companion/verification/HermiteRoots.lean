import HeatChecks
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology
namespace HeatChecks

theorem phys_derivative (n : ℕ) :
    (phys (n+1)).derivative = C (2*(n+1:ℝ)) * phys n := by
  induction n with
  | zero => simp [phys, derivative_mul, map_ofNat]
  | succ n ih =>
    conv_lhs => rw [phys]
    rw [derivative_sub, derivative_mul, ih, derivative_C_mul]
    simp [phys, derivative_mul, map_ofNat]
    ring

theorem phys_growth (n : ℕ) :
    (phys n).degree = (n : WithBot ℕ) ∧ (phys n).leadingCoeff = (2:ℝ)^n := by
  induction n with
  | zero => simp [phys]
  | succ n ih =>
    have htwo : (2:ℝ[X]) = C (2:ℝ) := by simp [map_ofNat]
    have hdeg : (2 * X * phys n : ℝ[X]).degree = ((n+1:ℕ) : WithBot ℕ) := by
      rw [degree_mul, degree_mul, degree_X, ih.1]
      simp
      rw [htwo, degree_C (by norm_num), zero_add, add_comm]
    have hlt : (phys n).derivative.degree < (2 * X * phys n : ℝ[X]).degree := by
      apply lt_of_le_of_lt (degree_derivative_le)
      rw [hdeg, ih.1]
      exact_mod_cast Nat.lt_succ_self n
    rw [phys, degree_sub_eq_left_of_degree_lt hlt, leadingCoeff_sub_of_degree_lt hlt]
    exact ⟨hdeg, by rw [leadingCoeff_mul, leadingCoeff_mul, htwo, leadingCoeff_C, leadingCoeff_X, ih.2, pow_succ]; ring⟩

/-- Sign chart needed on the last root interval; slope at the final root is positive. -/
structure LastSigns (n : ℕ) (a z : ℝ) : Prop where
  lt_root : a < z
  root : (phys n).eval z = 0
  slope : 0 < (phys n).derivative.eval z
  negative : ∀ x, a < x → x < z → (phys n).eval x < 0
  positive : ∀ x, z < x → 0 < (phys n).eval x

theorem nextLastSigns {n : ℕ} {a z : ℝ} (h : LastSigns n a z) :
    ∃ w, LastSigns (n+1) z w := by
  let p := phys (n+1)
  have h0 : p.eval z < 0 := by simp [p,phys,h.root,h.slope]
  have grow := phys_growth (n+1)
  have top : Tendsto (fun x => p.eval x) atTop atTop := by
    apply p.tendsto_atTop_of_leadingCoeff_nonneg
    · rw [grow.1]; exact_mod_cast Nat.zero_lt_succ n
    · rw [grow.2]; positivity
  obtain ⟨t,ht⟩ := ((eventually_gt_atTop z).and (top.eventually (eventually_gt_atTop 0))).exists
  have slope (x : ℝ) (hx : z < x) : 0 < p.derivative.eval x := by
    simp only [p, phys_derivative, eval_mul, eval_C]
    exact mul_pos (by positivity) (h.positive x hx)
  have mono : StrictMonoOn (fun x => p.eval x) (Ici z) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_iff_continuousAt.mpr (fun x => (p.hasDerivAt x).continuousAt)).continuousOn
    intro x hx
    rw [interior_Ici] at hx
    rw [p.deriv]
    exact slope x hx
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc (f := fun x => p.eval x) ht.1.le (continuous_iff_continuousAt.mpr (fun x => (p.hasDerivAt x).continuousAt)).continuousOn
    (show (0:ℝ) ∈ Icc (p.eval z) (p.eval t) from ⟨h0.le,ht.2.le⟩)
  have hzw : z < w := lt_of_le_of_ne hw.1 (by intro hz; subst w; linarith)
  refine ⟨w, hzw, he, slope w hzw, ?_, ?_⟩
  · intro x hx hxw
    exact (mono hx.le hzw.le hxw).trans_eq he
  · intro x hx
    exact he ▸ mono hzw.le (hzw.trans hx).le hx

theorem allLastSigns (n : ℕ) : ∃ a z, LastSigns (n+1) a z := by
  induction n with
  | zero =>
    refine ⟨-1,0, by norm_num, by simp [phys], by norm_num [phys,derivative_mul], ?_, ?_⟩
    · intro x _ hx; simpa [phys] using mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<2) hx
    · intro x hx; simpa [phys] using mul_pos (by norm_num : (0:ℝ)<2) hx
  | succ n ih =>
    obtain ⟨a,z,h⟩ := ih
    obtain ⟨w,hw⟩ := nextLastSigns h
    exact ⟨z,w,hw⟩

theorem quartic_endpoint_all_orders (n : ℕ) :
    ∃ z : ℝ, (phys (n+1)).eval z = 0 ∧
      (∀ y, z < y → 0 < (phys (n+1)).eval y) ∧
      ∀ l : ℝ, (∀ x : ℝ, 0 ≤ x → 0 ≤ (-1:ℝ)^(n+1) * deriv^[n+1] (weight l) x)
        ↔ l ≤ -2*z := by
  obtain ⟨a,z,h⟩ := allLastSigns n
  refine ⟨z,h.root,h.positive,fun l => quartic_sign_endpoint _ _ _ _ h.lt_root ?_ h.negative⟩
  intro x hx
  rcases hx.eq_or_lt with he|hlt
  · simp [← he,h.root]
  · exact (h.positive x hlt).le

/-- In the band between successive odd derivative thresholds, translate the
unique zero. No root sign or interlacing hypothesis is supplied by the caller. -/
theorem outer_band_zero (n : ℕ) :
    ∃ z w : ℝ, (phys (n+1)).eval z = 0 ∧ (phys (n+2)).eval w = 0 ∧ z < w ∧
      ∀ l : ℝ, -2*w < l → l < -2*z →
        0 < w+l/2 ∧ ∀ x ≥ (0:ℝ), deriv^[n+2] (weight l) x = 0 ↔ x = w+l/2 := by
  obtain ⟨a,z,h⟩ := allLastSigns n
  obtain ⟨w,k⟩ := nextLastSigns h
  refine ⟨z,w,h.root,k.root,k.lt_root,?_⟩
  intro l hl hu
  have uniq : ∀ y ≥ -l/2, (phys (n+2)).eval y = 0 → y=w := by
    intro y hy he
    rcases lt_trichotomy y w with hlt | heq | hgt
    · exact False.elim ((k.negative y (by linarith) hlt).ne he)
    · exact heq
    · exact False.elim ((k.positive y hgt).ne' he)
  obtain ⟨hx, hm⟩ := moving_zero _ w l k.root uniq hl
  refine ⟨hx,?_⟩
  intro x hxx
  rw [rodrigues]
  simpa [weight] using hm x hxx

theorem quartic_uniform_tail (m : ℕ) (L : ℝ) :
    ∃ R : ℝ, ∀ l ≤ L, ∀ x ≥ R, 0 < (-1:ℝ)^m * deriv^[m] (weight l) x := by
  cases m with
  | zero => exact ⟨0, by intro l _ x _; simp [weight, Real.exp_pos]⟩
  | succ n =>
    obtain ⟨a,z,h⟩ := allLastSigns n
    refine ⟨z+L/2+1, ?_⟩
    intro l hl x hx
    rw [rodrigues, ← mul_assoc, ← mul_pow]
    simp only [neg_mul_neg, one_mul, one_pow]
    exact mul_pos (h.positive _ (by linarith)) (Real.exp_pos _)

end HeatChecks
#print axioms HeatChecks.quartic_endpoint_all_orders
#print axioms HeatChecks.outer_band_zero
#print axioms HeatChecks.quartic_uniform_tail

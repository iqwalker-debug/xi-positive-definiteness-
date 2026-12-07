/-
XiVerify.Quartic — quartic weight (draft 588a…, 28 Nov 2026, Theorem 3 and §3 of 058f…):
"Rodrigues: (−1)^m g^{(m)} = e^{−x²+λx} H_m(x − λ/2)", "E_{2m+1} = −2 z_m (z_m the largest
zero of the physicists' H_m)", "Dimensions three, five and seven give 0, −√2, −√6."
Written 7 Dec 2026 (CT). No sorry.
Scope: the Rodrigues identity is proved for every m. The endpoint step uses the odd-dimension
criterion (density ∝ (−1)^m g^{(m)} ≥ 0 for all x ≥ 0) as the definition `OddOk`; with it the
endpoints are verified for m = 1, 2, 3 only.
-/
import Mathlib

open Polynomial

namespace XiVerify.Quartic

/-- Physicists' Hermite polynomials via H_{m+1} = 2X·H_m − H_m'. -/
noncomputable def Hp : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => 2 * X * Hp n - derivative (Hp n)

/-- Quartic weight in squared radius: g(x) = exp(−x² + λx). -/
noncomputable def g (l : ℝ) (x : ℝ) : ℝ := Real.exp (-x^2 + l*x)

lemma hasDerivAt_g (l x : ℝ) : HasDerivAt (g l) ((-2*x + l) * g l x) x := by
  unfold g
  have h : HasDerivAt (fun x : ℝ => -x^2 + l*x) (-(2*x) + l) x := by
    have := ((hasDerivAt_pow 2 x).neg).add ((hasDerivAt_id x).const_mul l)
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · simp
    · simp
  have := h.exp
  convert this using 1; ring

/-- Rodrigues formula: (−1)^m g^{(m)}(x) = H_m(x − λ/2) g(x), for every m. -/
theorem rodrigues (l : ℝ) (m : ℕ) :
    iteratedDeriv m (g l) = fun x => (-1)^m * ((Hp m).eval (x - l/2) * g l x) := by
  induction m with
  | zero => funext x; simp [Hp]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have hp : HasDerivAt (fun x => (Hp n).eval (x - l/2)) ((derivative (Hp n)).eval (x - l/2)) x := by
      have := (Hp n).hasDerivAt (x - l/2)
      have h2 := this.comp x ((hasDerivAt_id x).sub_const (l/2))
      simp only [id, mul_one] at h2
      exact h2
    have hd := ((hp.mul (hasDerivAt_g l x)).const_mul ((-1:ℝ)^n))
    refine Eq.trans hd.deriv ?_
    simp only [Hp, eval_sub, eval_mul, eval_X, eval_ofNat]
    ring

/-- Odd-dimension criterion (input, not proved here): λ is admissible in dimension 2m+1 iff
(−1)^m g^{(m)} ≥ 0 on x ≥ 0. -/
def OddOk (l : ℝ) (m : ℕ) : Prop := ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1)^m * iteratedDeriv m (g l) x

lemma oddOk_iff (l : ℝ) (m : ℕ) : OddOk l m ↔ ∀ x : ℝ, 0 ≤ x → 0 ≤ (Hp m).eval (x - l/2) := by
  unfold OddOk
  have hg : ∀ x, 0 < g l x := fun x => Real.exp_pos _
  constructor
  · intro h x hx
    have := h x hx
    rw [rodrigues] at this
    have e : (-1:ℝ)^m * ((-1)^m * ((Hp m).eval (x - l/2) * g l x)) = (Hp m).eval (x - l/2) * g l x := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    rw [e] at this
    exact nonneg_of_mul_nonneg_left this (hg x)
  · intro h x hx
    rw [rodrigues]
    have e : (-1:ℝ)^m * ((-1)^m * ((Hp m).eval (x - l/2) * g l x)) = (Hp m).eval (x - l/2) * g l x := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    rw [e]; exact mul_nonneg (h x hx) (hg x).le

lemma H1 (y : ℝ) : (Hp 1).eval y = 2*y := by simp [Hp]
lemma H2 (y : ℝ) : (Hp 2).eval y = 4*y^2 - 2 := by simp [Hp]; ring
lemma H3 (y : ℝ) : (Hp 3).eval y = 8*y^3 - 12*y := by simp [Hp]; ring

/-- E₃ = 0. -/
theorem E3 (l : ℝ) : OddOk l 1 ↔ l ≤ 0 := by
  rw [oddOk_iff]; simp only [H1]
  constructor
  · intro h; have := h 0 le_rfl; linarith
  · intro hl x hx; linarith

/-- E₅ = −√2. -/
theorem E5 (l : ℝ) : OddOk l 2 ↔ l ≤ -Real.sqrt 2 := by
  rw [oddOk_iff]; simp only [H2]
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  constructor
  · intro h
    by_contra hc; push Not at hc
    -- take x = max 0 (l/2) so that y = max(-l/2, 0) has 2y² < 1
    rcases le_or_gt l 0 with hl | hl
    · have := h 0 le_rfl
      nlinarith [mul_pos (show 0 < Real.sqrt 2 + l by linarith) (show 0 < Real.sqrt 2 - l by linarith)]
    · have := h (l/2) (by linarith); nlinarith
  · intro hl x hx
    have : Real.sqrt 2 / 2 ≤ x - l/2 := by linarith
    have h2 : (Real.sqrt 2 / 2)^2 ≤ (x - l/2)^2 := pow_le_pow_left₀ (by positivity) this 2
    nlinarith

/-- E₇ = −√6. -/
theorem E7 (l : ℝ) : OddOk l 3 ↔ l ≤ -Real.sqrt 6 := by
  rw [oddOk_iff]; simp only [H3]
  have s6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have s0 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg _
  have s1 : 2 < Real.sqrt 6 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor
  · intro h
    by_contra hc; push Not at hc
    -- y ranges over [−l/2, ∞) with −l/2 < √6/2; pick y = max(−l/2, 1/2) < √6/2, y > 0
    set y := max (-l/2) (1/2) with hy
    have hy0 : 1/2 ≤ y := le_max_right _ _
    have hyl : -l/2 ≤ y := le_max_left _ _
    have hy6 : y < Real.sqrt 6 / 2 := by
      rcases max_cases (-l/2) (1/2) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [hy, e] <;> linarith
    have := h (y + l/2) (by linarith)
    rw [show y + l/2 - l/2 = y by ring] at this
    have : y^2 < 6/4 := by
      have := pow_lt_pow_left₀ hy6 (by linarith) (by norm_num : (2:ℕ) ≠ 0)
      nlinarith
    nlinarith
  · intro hl x hx
    have : Real.sqrt 6 / 2 ≤ x - l/2 := by linarith
    have h2 : (Real.sqrt 6 / 2)^2 ≤ (x - l/2)^2 := pow_le_pow_left₀ (by positivity) this 2
    have hpos : 0 ≤ x - l/2 := by linarith
    have : 0 ≤ (x - l/2) * (8*(x - l/2)^2 - 12) := mul_nonneg hpos (by nlinarith)
    nlinarith

end XiVerify.Quartic

#print axioms XiVerify.Quartic.rodrigues
#print axioms XiVerify.Quartic.E3
#print axioms XiVerify.Quartic.E5
#print axioms XiVerify.Quartic.E7

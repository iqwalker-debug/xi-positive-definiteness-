/-
XiVerify.Sextic — Theorem 4 of "quartic and sextic Freud" draft (28 Nov 2026, file 058f…):
"Put a = 24^{-1/3}. The dimension-five endpoint is E5(τ) = −√(−2τ) for τ ≤ −3a,
 −τ²/3 − 9a² for τ ≥ −3a. At this parameter the unique spectral zero has squared radius
 max(0, τ/3 + a)."
Written 7 Dec 2026 (CT). No sorry.

Scope (honest): the paper's proof reduces membership in A5 to the two sign conditions
  (D3)  h(x) − λ ≥ 0  and  (D5) (h(x) − λ)² − h'(x) ≥ 0  for all x ≥ 0,  h = 3x² − 2τx,
coming from (−1)^j g^{(j)} = P_j g with g = exp(−x³ + τx² + λx) and the odd-dimension
criterion (Paper II Lemma 1). We take that criterion as the definition `D5ok` and verify the
optimisation exactly: the admissible λ form (−∞, E5(τ)], plus the contact point.
-/
import Mathlib

namespace XiVerify.Sextic

/-- Odd-dimension sign conditions for d = 3 and d = 5 in squared radius x ≥ 0. -/
def D5ok (τ l : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → 0 ≤ 3*x^2 - 2*τ*x - l ∧ 0 ≤ (3*x^2 - 2*τ*x - l)^2 - (6*x - 2*τ)

/-- The paper's endpoint, for a given a with a³ = 1/24. -/
noncomputable def E5 (a τ : ℝ) : ℝ := if τ ≤ -3*a then -Real.sqrt (-2*τ) else -τ^2/3 - 9*a^2

lemma a_cube : ((24:ℝ) ^ (-(1/3:ℝ))) ^ 3 = 1/24 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg_one]

lemma a_pos : 0 < (24:ℝ) ^ (-(1/3:ℝ)) := Real.rpow_pos_of_pos (by norm_num) _

theorem endpoint_iff_general {a : ℝ} (ha : 0 < a) (ha3 : a^3 = 1/24) (τ l : ℝ) :
    D5ok τ l ↔ l ≤ E5 a τ := by
  have h144 : 144 * a^4 = 6 * a := by nlinarith [ha3]
  unfold E5
  constructor
  · intro h
    split_ifs with hτ
    · obtain ⟨h1, h2⟩ := h 0 le_rfl
      have hl : l ≤ 0 := by nlinarith
      have : Real.sqrt (-2*τ) ≤ -l := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      linarith
    · push Not at hτ
      have hx : 0 ≤ a + τ/3 := by linarith
      obtain ⟨h1, h2⟩ := h (a + τ/3) hx
      have eA : 3*(a+τ/3)^2 - 2*τ*(a+τ/3) - l = 3*a^2 - τ^2/3 - l := by ring
      have eB : 6*(a+τ/3) - 2*τ = 6*a := by ring
      rw [eA] at h1 h2; rw [eB] at h2
      by_contra hc
      push Not at hc
      have hA : 3*a^2 - τ^2/3 - l < 12*a^2 := by linarith
      have : (3*a^2 - τ^2/3 - l)^2 < (12*a^2)^2 := by
        apply pow_lt_pow_left₀ hA h1 (by norm_num)
      nlinarith
  · intro hl x hx
    split_ifs at hl with hτ
    · set s := Real.sqrt (-2*τ) with hs
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hs2 : s^2 = -2*τ := Real.sq_sqrt (by linarith)
      have hs6 : 6*a ≤ s^2 := by linarith
      have hs12 : 12*a^2 ≤ s := by
        by_contra hc; push Not at hc
        have : s^2 < (12*a^2)^2 := pow_lt_pow_left₀ hc hs0 (by norm_num)
        nlinarith
      have hs3 : 3 ≤ s^3 := by
        have : s^3 = s * s^2 := by ring
        rw [this]
        have : 12*a^2 * (6*a) ≤ s * s^2 := mul_le_mul hs12 hs6 (by positivity) hs0
        nlinarith
      set Q := 3*x^2 + s^2*x + s with hQ
      have hP : Q ≤ 3*x^2 - 2*τ*x - l := by rw [hQ, hs2]; linarith
      have hQ0 : 0 ≤ Q := by positivity
      refine ⟨by linarith, ?_⟩
      have hQ2 : Q^2 ≤ (3*x^2 - 2*τ*x - l)^2 := pow_le_pow_left₀ hQ0 hP 2
      have : s^2 + 2*s^3*x ≤ Q^2 := by
        have : Q^2 = s^2 + 2*s*(3*x^2 + s^2*x) + (3*x^2+s^2*x)^2 := by rw [hQ]; ring
        rw [this]; nlinarith [sq_nonneg (3*x^2+s^2*x), mul_nonneg hs0 (sq_nonneg x)]
      nlinarith
    · push Not at hτ
      set y := x - τ/3 with hy
      have eP : 3*x^2 - 2*τ*x - l = 3*y^2 - τ^2/3 - l := by rw [hy]; ring
      have eD : 6*x - 2*τ = 6*y := by rw [hy]; ring
      rw [eP, eD]
      have hP : 3*y^2 + 9*a^2 ≤ 3*y^2 - τ^2/3 - l := by linarith
      have h0 : 0 ≤ 3*y^2 + 9*a^2 := by positivity
      refine ⟨by linarith, ?_⟩
      have hsq := pow_le_pow_left₀ h0 hP 2
      rcases le_or_gt y 0 with hy0 | hy0
      · nlinarith
      · have key : (3*y^2 + 9*a^2)^2 - 144*a^3*y = 9*(y-a)^2*(y^2 + 2*a*y + 9*a^2) := by ring
        have : 0 ≤ 9*(y-a)^2*(y^2 + 2*a*y + 9*a^2) := by positivity
        have h6 : 6*y = 144*a^3*y := by rw [ha3]; ring
        nlinarith

/-- Theorem 4 with a = 24^{-1/3}: the set of admissible λ is exactly (−∞, E5(τ)]. -/
theorem theorem4_endpoint (τ l : ℝ) :
    D5ok τ l ↔ l ≤ E5 ((24:ℝ) ^ (-(1/3:ℝ))) τ :=
  endpoint_iff_general a_pos a_cube τ l

/-- Contact: at λ = E5(τ), the D5 polynomial vanishes at x = max(0, τ/3 + a). -/
theorem theorem4_contact {a : ℝ} (ha : 0 < a) (ha3 : a^3 = 1/24) (τ : ℝ) :
    let x := max 0 (τ/3 + a)
    (3*x^2 - 2*τ*x - E5 a τ)^2 - (6*x - 2*τ) = 0 := by
  intro x
  have h144 : 144 * a^4 = 6 * a := by nlinarith [ha3]
  unfold E5
  split_ifs with hτ
  · have hx : x = 0 := max_eq_left (by linarith)
    rw [hx]; have := Real.sq_sqrt (show 0 ≤ -2*τ by linarith); nlinarith
  · have hx : x = τ/3 + a := max_eq_right (by push Not at hτ; linarith)
    rw [hx]; nlinarith

/-- τ = 0 case quoted in the paper: E5(0) = −9/24^{2/3}, i.e. −9a². -/
theorem tau_zero : E5 ((24:ℝ) ^ (-(1/3:ℝ))) 0 = -9 * ((24:ℝ) ^ (-(1/3:ℝ)))^2 := by
  unfold E5
  rw [if_neg (show ¬ ((0:ℝ) ≤ -3 * (24:ℝ) ^ (-(1/3:ℝ))) by have := a_pos; linarith)]; ring

end XiVerify.Sextic

#print axioms XiVerify.Sextic.theorem4_endpoint
#print axioms XiVerify.Sextic.theorem4_contact
#print axioms XiVerify.Sextic.tau_zero

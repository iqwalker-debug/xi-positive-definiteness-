/-
XiVerify.PaperIII — local Lean checks for "Finite witnesses for failure of positive
definiteness in quadratic Dirichlet L-functions" (Paper III, preprint v1, 25 Nov 2026).
Written 7 Dec 2026 (CT). No sorry; axioms audited with #print axioms at the end.

Source definition (§1): H_p(z) = Σ_{n≥1} n χ_p(n) z^{n²}.
We work with an abstract coefficient sequence χ : ℕ → ℝ with |χ n| ≤ 1, which covers every
quadratic character; only the listed values are used.
-/
import Mathlib

open Finset

namespace XiVerify.PaperIII

/-- The theta-type series of Paper III, for an arbitrary bounded coefficient sequence. -/
noncomputable def H (χ : ℕ → ℝ) (z : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) * χ n * z ^ (n ^ 2)

lemma term_le (χ : ℕ → ℝ) (hχ : ∀ n, |χ n| ≤ 1) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    {n k : ℕ} (hk : k * n ≤ n ^ 2) :
    (n : ℝ) * χ n * z ^ (n ^ 2) ≤ (n : ℝ) * (z ^ k) ^ n := by
  have h1 : (n : ℝ) * χ n * z ^ (n ^ 2) ≤ (n : ℝ) * z ^ (n ^ 2) := by
    have hp : 0 ≤ (n : ℝ) * z ^ (n ^ 2) := by positivity
    have hc : χ n ≤ 1 := (abs_le.mp (hχ n)).2
    nlinarith
  have h2 : z ^ (n ^ 2) ≤ (z ^ k) ^ n := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one hz0 hz1 hk
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 hn]

lemma abs_term_le (χ : ℕ → ℝ) (hχ : ∀ n, |χ n| ≤ 1) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (n : ℕ) : ‖(n : ℝ) * χ n * z ^ (n ^ 2)‖ ≤ (n : ℝ) * z ^ n := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ n),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ z ^ (n ^ 2))]
  have h2 : z ^ (n ^ 2) ≤ z ^ n := pow_le_pow_of_le_one hz0 hz1 (Nat.le_self_pow (by norm_num) n)
  have hn : (0 : ℝ) ≤ n := by positivity
  have hc := hχ n
  calc (n : ℝ) * |χ n| * z ^ (n ^ 2) ≤ (n : ℝ) * 1 * z ^ n := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hc hn) h2 (by positivity) (by positivity)
    _ = (n : ℝ) * z ^ n := by ring

lemma summable_H (χ : ℕ → ℝ) (hχ : ∀ n, |χ n| ≤ 1) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable (fun n : ℕ => (n : ℝ) * χ n * z ^ (n ^ 2)) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) * z ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_nonneg hz0]; exact hz1)).summable
  exact Summable.of_norm_bounded hs (abs_term_le χ hχ hz0 hz1.le)

/-- Paper III, hand class p ≡ 19 (mod 24): "χ(2) = χ(3) = −1, χ(4) = 1, z = 4/5 gives
H < −1/4". Stated for every coefficient sequence with |χ n| ≤ 1, χ 1 = 1, χ 2 = χ 3 = −1,
χ 4 = 1 (a quadratic character has χ(1)=1 and χ(4)=χ(2)²=1).
Tail bounded by Σ_{n≥5} n (z⁵)ⁿ instead of the paper's ratio series; the conclusion is the
paper's. -/
theorem hand_class_19_mod_24 (χ : ℕ → ℝ) (hχ : ∀ n, |χ n| ≤ 1)
    (h1 : χ 1 = 1) (h2 : χ 2 = -1) (h3 : χ 3 = -1) (h4 : χ 4 = 1) :
    H χ (4 / 5) < -1 / 4 := by
  set z : ℝ := 4 / 5 with hz
  set w : ℝ := z ^ 5 with hw
  have hz0 : (0 : ℝ) ≤ z := by norm_num [hz]
  have hz1 : z < 1 := by norm_num [hz]
  have hw0 : 0 ≤ w := by positivity
  have hw1 : ‖w‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hw0, hw, hz]; norm_num
  set f : ℕ → ℝ := fun n => (n : ℝ) * χ n * z ^ (n ^ 2) with hf
  set c : ℕ → ℝ := fun n => if n < 5 then f n - (n : ℝ) * w ^ n else 0 with hc
  set B : ℕ → ℝ := fun n => (n : ℝ) * w ^ n + c n with hB
  have hgeo : HasSum (fun n : ℕ => (n : ℝ) * w ^ n) (w / (1 - w) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hw1
  have hcs : HasSum c (∑ n ∈ range 5, c n) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    simp [hc, show ¬ n < 5 by omega]
  have hBs : HasSum B (w / (1 - w) ^ 2 + ∑ n ∈ range 5, c n) := hgeo.add hcs
  have hle : ∀ n, f n ≤ B n := by
    intro n
    by_cases hn : n < 5
    · simp [hB, hc, hn]
    · have := term_le χ hχ hz0 hz1.le (n := n) (k := 5) (by
        push Not at hn; nlinarith)
      simp only [hB, hc, hn, ite_false, add_zero]
      exact this
  have hfs : Summable f := summable_H χ hχ hz0 hz1
  have key : H χ z ≤ w / (1 - w) ^ 2 + ∑ n ∈ range 5, c n := by
    rw [← hBs.tsum_eq]; exact hfs.tsum_le_tsum hle hBs.summable
  have hval : w / (1 - w) ^ 2 + ∑ n ∈ range 5, c n < -1 / 4 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc, hf, hw, hz]
    norm_num [h1, h2, h3, h4]
  exact lt_of_le_of_lt key hval


/-- Paper III §3: "For 0 < z ≤ 1/2, all masks satisfy A_m(z) ≥ z − Σ_{n≥2} n z^{n²} > 0."
Proved for the full series H with any |χ n| ≤ 1 and χ 1 = 1 (bound Σ_{n≥2} n (z²)ⁿ instead of the
paper's ratio series 2z⁴/(1 − (3/2)z⁵)). -/
theorem small_z_positive (χ : ℕ → ℝ) (hχ : ∀ n, |χ n| ≤ 1) (h1 : χ 1 = 1)
    {z : ℝ} (hz0 : 0 < z) (hz : z ≤ 1/2) : 0 < H χ z := by
  set u : ℝ := z ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1/4 := by rw [hu]; nlinarith
  have hun : ‖u‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hu0]; linarith
  set f : ℕ → ℝ := fun n => (n : ℝ) * χ n * z ^ (n ^ 2) with hf
  set c : ℕ → ℝ := fun n => if n < 2 then f n + (n : ℝ) * u ^ n else 0 with hc
  set L : ℕ → ℝ := fun n => -((n : ℝ) * u ^ n) + c n with hL
  have hgeo : HasSum (fun n : ℕ => (n : ℝ) * u ^ n) (u / (1 - u) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hun
  have hcs : HasSum c (∑ n ∈ range 2, c n) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    simp only [hc, if_neg (show ¬ n < 2 by omega)]
  have hLs : HasSum L (-(u / (1 - u) ^ 2) + ∑ n ∈ range 2, c n) := hgeo.neg.add hcs
  have hnχ : ∀ n, |(-χ) n| ≤ 1 := fun n => by simpa using hχ n
  have hle : ∀ n, L n ≤ f n := by
    intro n
    by_cases hn : n < 2
    · simp only [hL, hc, if_pos hn]; linarith
    · have := term_le (-χ) hnχ hz0.le (by linarith) (n := n) (k := 2) (by
        push Not at hn; nlinarith)
      simp only [hL, hc, hn, ite_false, add_zero, Pi.neg_apply] at this ⊢
      linarith
  have hfs : Summable f := summable_H χ hχ hz0.le (by linarith)
  have key : -(u / (1 - u) ^ 2) + ∑ n ∈ range 2, c n ≤ H χ z := by
    rw [← hLs.tsum_eq]; exact hLs.summable.tsum_le_tsum hle hfs
  refine lt_of_lt_of_le ?_ key
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc, hf, h1]
  norm_num
  have h1u : 0 < 1 - u := by linarith
  rw [div_lt_iff₀ (by positivity)]
  have : (9:ℝ)/16 ≤ (1 - u) ^ 2 := by nlinarith
  rw [hu]; nlinarith [mul_le_mul_of_nonneg_left this hz0.le]

/-- The paper's own rational bound for the hand class:
z − 2z⁴ − 3z⁹ + 4z¹⁶ + 5z²⁵/(1 − (6/5)z¹¹) < −1/4 at z = 4/5. -/
theorem hand_class_paper_expression :
    ((4:ℝ)/5) - 2*(4/5)^4 - 3*(4/5)^9 + 4*(4/5)^16 + 5*(4/5)^25/(1 - (6/5)*(4/5)^11) < -1/4 := by
  norm_num

/-- The ratio step used by the paper: (1 + 1/n) z^{2n+1} ≤ (6/5) z^{11} for n ≥ 5, 0 ≤ z ≤ 1. -/
theorem ratio_step {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) {n : ℕ} (hn : 5 ≤ n) :
    (1 + 1 / (n:ℝ)) * z ^ (2*n+1) ≤ 6/5 * z ^ 11 := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have a : 1 + 1 / (n:ℝ) ≤ 6/5 := by
    have : 1 / (n:ℝ) ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) hn'
    linarith
  have b : z ^ (2*n+1) ≤ z ^ 11 := pow_le_pow_of_le_one hz0 hz1 (by omega)
  have : 0 ≤ z ^ (2*n+1) := by positivity
  nlinarith

/-- Theorem 1 count arithmetic (the mask counts themselves are not re-derived here). -/
theorem count_arithmetic :
    (2:ℕ) ^ 18 = 262144 ∧ 262144 / 2 + 1 = 131073 ∧ 129903 < 131073 ∧ 131073 ≤ 131854 ∧
    ((131854 : ℚ) / 262144 = 65927 / 131072) ∧
    (0.502983 < (65927 : ℚ) / 131072 ∧ (65927 : ℚ) / 131072 < 0.502984) ∧
    (0.508556 < (133315 : ℚ) / 262144 ∧ (133315 : ℚ) / 262144 < 0.508557) ∧
    132606 + 709 = 133315 ∧ 132606 - 1461 + 709 = 131854 := by
  norm_num

/-- Proposition 2 numerics for the actual grid z₀ = 1999/2000, M = 45:
π(45) = 14, 45·46 = 2070 > 2000 > 1/(−log z₀), (2070 − 2000)/2 = 35, density 2^{-14} = 1/16384. -/
theorem prop2_grid_numerics :
    Nat.primeCounting 45 = 14 ∧ 45 * 46 = 2070 ∧
    1 / (-Real.log (1999/2000)) < 2000 ∧ ((2070:ℝ) - 2000) / 2 = 35 ∧ (2:ℕ) ^ 14 = 16384 := by
  refine ⟨?_, by norm_num, ?_, by norm_num, by norm_num⟩
  · decide
  · have hlog : Real.log (1999/2000) < 1999/2000 - 1 := by
      apply Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
    have hpos : 0 < -Real.log (1999/2000) := by norm_num at hlog ⊢; linarith
    rw [div_lt_iff₀ hpos]; norm_num at hlog ⊢; linarith

end XiVerify.PaperIII

#print axioms XiVerify.PaperIII.hand_class_19_mod_24
#print axioms XiVerify.PaperIII.hand_class_paper_expression
#print axioms XiVerify.PaperIII.ratio_step
#print axioms XiVerify.PaperIII.small_z_positive
#print axioms XiVerify.PaperIII.count_arithmetic
#print axioms XiVerify.PaperIII.prop2_grid_numerics

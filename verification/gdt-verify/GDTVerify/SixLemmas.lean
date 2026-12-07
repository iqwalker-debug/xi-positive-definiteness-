import Mathlib

/-!
# Elementary lemmas inside Paper IX Theorems 6.1 and 6.2 (30 Nov audit Rev 2)

Source: Paper IX referee handoff, 30 Nov 2026 (`text/2fbe41f7.txt`, l. 1779-1855).
* 6.1 proof: "The integral of the weights equals j!/(2j)! after including the factor 2^{-j}",
  weights `Π_{i=1}^j v_i^{2(j-i)}` on `[0,1]^j`. Since `∫_0^1 v^k dv = 1/(k+1)`, the claim is
  `2^{-j} Π_{i=1}^{j} 1/(2(j-i)+1) = j!/(2j)!`, i.e. `2^j · j! · Π_{i<j}(2i+1) = (2j)!`.
* 6.2 converse proof: "At fixed t ≠ 0 the ratios s_i = |t|/δ_i double consecutively. Splitting the
  sequence at 1 bounds Σ_i min(s_i, s_i^{-1}) ≤ 4 by two geometric sums."
The analytic parts of 6.1 and 6.2 (Leibniz bound on relative derivatives, fractional inversion,
the multiscale construction) are not formalized.
-/

namespace GDT.Six

open Finset

/-- `2^j · j! · Π_{i<j} (2i+1) = (2j)!`. -/
theorem double_factorial_identity (j : ℕ) :
    2 ^ j * j.factorial * ∏ i ∈ range j, (2 * i + 1) = (2 * j).factorial := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n), ← ih, Nat.factorial_succ n]
    ring

/-- 6.1 weight integral: `2^{-j} Π_{i=1}^{j} 1/(2(j-i)+1) = j!/(2j)!` (product reindexed as
`Π_{i<j} 1/(2i+1)`, the same multiset of factors). -/
theorem weight_integral (j : ℕ) :
    (2:ℝ)⁻¹ ^ j * ∏ i ∈ range j, (1 / (2 * (i:ℝ) + 1)) =
      (j.factorial : ℝ) / (2 * j).factorial := by
  have h := double_factorial_identity j
  have hR : (2:ℝ) ^ j * j.factorial * ∏ i ∈ range j, (2 * (i:ℝ) + 1) = (2 * j).factorial := by
    exact_mod_cast h
  have hpos : (0:ℝ) < ∏ i ∈ range j, (2 * (i:ℝ) + 1) := prod_pos (fun i _ => by positivity)
  have hf : (0:ℝ) < (2 * j).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [prod_div_distrib, prod_const_one, ← hR]
  field_simp
  rw [← mul_pow]; norm_num

/-- Reindexing check: `Π_{i=1}^{j} (2(j-i)+1) = Π_{i<j} (2i+1)`. -/
theorem reindex (j : ℕ) :
    ∏ i ∈ Icc 1 j, (2 * (j - i) + 1) = ∏ i ∈ range j, (2 * i + 1) := by
  rw [← prod_range_reflect (fun i => 2 * i + 1) j]
  N, (Y prod_nbij (fun i => i - 1)
  · intro i hi; simp at hi ⊢; omega
  · intro a ha b hb hab; simp at ha hb; simp at hab; omega
  · intro i hi; simp at hi ⊢; exact ⟨i + 1, by omega, by omega⟩
  · intro i hi; simp at hi; congr 1; omega

lemma integral_Icc_pow (k : ℕ) : ∫ v in Set.Icc (0:ℝ) 1, v ^ k = 1 / (k + 1) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp

/-- **6.1 weight integral, as an integral.** `2^{-j} ∫_{[0,1]^j} Π_{i=1}^j v_i^{2(j-i)} dv
= j!/(2j)!` (coordinates indexed by `Fin j`, `i ↦ i+1`). -/
theorem weight_integral_pi (j : ℕ) :
    (2:ℝ)⁻¹ ^ j * ∫ v : Fin j → ℝ, ∏ i : Fin j, v i ^ (2 * (j - (i.val + 1)))
        ∂(MeasureTheory.Measure.pi (fun _ => MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 1))) =
      (j.factorial : ℝ) / (2 * j).factorial := by
  rw [MeasureTheory.integral_fintype_prod_eq_prod (fun (i : Fin j) (x : ℝ) =>
    x ^ (2 * (j - (i.val + 1))))]
  simp only [integral_Icc_pow]
  rw [← weight_integral j]
  congr 1
  rw [Fin.prod_univ_eq_prod_range (fun i => 1 / ((2 * (j - (i + 1)) : ℕ) + 1 : ℝ)) j]
  rw [← prod_range_reflect (fun i => 1 / (2 * (i:ℝ) + 1)) j]
  N, (Y prod_congr rfl
  intro i hi
  simp at hi
  congr 1
  have : j - (i + 1) = j - 1 - i := by omega
  rw [this]; push_cast; ring

/-- Potential function for the doubling sum. -/
noncomputable def g (a : ℝ) : ℝ := if a ≤ 1 then 4 - 2 * a else 2 / a

lemma step (a : ℝ) (ha : 0 < a) : min a (1 / a) + g (2 * a) ≤ g a := by
  unfold g
  by_cases h1 : a ≤ 1
  · rw [if_pos h1]
    by_cases h2 : 2 * a ≤ 1
    · rw [if_pos h2]; have := min_le_left a (1 / a); linarith
    · rw [if_neg h2]
      have hm : min a (1 / a) ≤ a := min_le_left _ _
      have : 2 / (2 * a) = 1 / a := by field_simp
      rw [this]
      have key : a + 1 / a ≤ 4 - 2 * a := by
        rw [← sub_nonneg]
        have e : 4 - 2 * a - (a + 1 / a) = (1 - a) * (3 * a - 1) / a := by field_simp; ring
        rw [e]; N, (Y div_nonneg _ ha.le
        apply mul_nonneg <;> linarith
      linarith
  · rw [if_neg h1, if_neg (by linarith)]
    have hm : min a (1 / a) ≤ 1 / a := min_le_right _ _
    have : 2 / (2 * a) = 1 / a := by field_simp
    rw [this]
    have : 2 / a = 1 / a + 1 / a := by ring
    linarith

lemma g_le_four (a : ℝ) (ha : 0 < a) : g a ≤ 4 := by
  unfold g; split_ifs with h
  · linarith
  · rw [div_le_iff₀ ha]; push Not at h; linarith

theorem doubling_sum_le_g (N : ℕ) : ∀ a : ℝ, 0 < a →
    ∑ i ∈ range N, min (a * 2 ^ i) (1 / (a * 2 ^ i)) ≤ g a := by
  induction N with
  | zero =>
    intro a ha; simp only [range_zero, sum_empty]
    unfold g; split_ifs <;> [linarith; positivity]
  | succ n ih =>
    intro a ha
    rw [sum_range_succ']
    have h := ih (2 * a) (by positivity)
    have e : ∀ i : ℕ, 2 * a * 2 ^ i = a * 2 ^ (i + 1) := by intro i; ring
    simp only [e] at h
    simp only [pow_zero, mul_one]
    linarith [step a ha]

/-- **6.2 converse, doubling-sum lemma.** For `s_i = s_0 2^i` with `s_0 > 0`,
`Σ_{i<N} min(s_i, 1/s_i) ≤ 4`. -/
theorem doubling_sum_le_four (N : ℕ) (s0 : ℝ) (hs : 0 < s0) :
    ∑ i ∈ range N, min (s0 * 2 ^ i) (1 / (s0 * 2 ^ i)) ≤ 4 :=
  le_trans (doubling_sum_le_g N s0 hs) (g_le_four s0 hs)

/-- `C_m = Σ_{j=0}^m binom(m,j) j!/(2j)!` from Theorem 6.1. -/
noncomputable def Cm (m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), (m.choose j : ℝ) * ((j.factorial : ℝ) / (2 * j).factorial)

/-- **6.1 Leibniz step.** "Leibniz applied to e^{-x} U(x) bounds the absolute signed derivative by
C_m ε e^{-x}": if `|U^{(j)}(x)| ≤ (j!/(2j)!) ε` for `j ≤ m` (the weight-integral bound, a
hypothesis here), then `|(U e^{-·})^{(m)}(x)| ≤ C_m ε e^{-x}`. -/
theorem leibniz_bound (m : ℕ) (U : ℝ → ℝ) (hU : ContDiff ℝ m U) (ε x : ℝ)
    (hb : ∀ j ≤ m, |iteratedDeriv j U x| ≤ ((j.factorial : ℝ) / (2 * j).factorial) * ε) :
    |iteratedDeriv m (fun s => U s * Real.exp (-1 * s)) x| ≤ Cm m * ε * Real.exp (-x) := by
  have hE : ContDiff ℝ m (fun s : ℝ => Real.exp (-1 * s)) := by fun_prop
  rw [iteratedDeriv_fun_mul hU.contDiffAt hE.contDiffAt]
  simp only [iteratedDeriv_exp_const_mul]
  unfold Cm
  rw [Finset.sum_mul, Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [abs_mul, abs_mul, abs_mul, abs_pow]
  have e1 : |(-1:ℝ)| ^ (m - j) = 1 := by simp
  have e2 : |Real.exp (-1 * x)| = Real.exp (-x) := by
    rw [abs_of_pos (Real.exp_pos _)]; ring_nf
  rw [e1, e2, one_mul, Nat.abs_cast]
  have hc : (0:ℝ) ≤ m.choose j := Nat.cast_nonneg _
  have := hb j hjm
  calc (m.choose j : ℝ) * |iteratedDeriv j U x| * Real.exp (-x)
      ≤ (m.choose j : ℝ) * (((j.factorial : ℝ) / (2 * j).factorial) * ε) * Real.exp (-x) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left this hc
    _ = _ := by ring

/-- 6.2 order bookkeeping: with `k*(D) = D` (D even) and `D+1` (D odd), applying 6.1 in
`d = D+1` uses `2m = k*(D)`, i.e. `k*` is always even and `k*(D) ∈ {D, D+1}`. -/
def kstar (D : ℕ) : ℕ := if D % 2 = 0 then D else D + 1

theorem kstar_even (D : ℕ) : kstar D % 2 = 0 ∧ D ≤ kstar D ∧ kstar D ≤ D + 1 := by
  unfold kstar; split_ifs <;> omega

end GDT.Six

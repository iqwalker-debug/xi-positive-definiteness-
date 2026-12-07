import Mathlib

/-!
# Dimension horizon (EJS Theorem E proof; manuscript Theorem E)

Sources (Ian Walker, read 6 Dec 2026):
* EJS "Recovering dimension capacity" (radial-LP section, `EJS-radial-lp.tex.txt`, lines 126-146):
  "Every admissible finite label satisfies D < 3 + sqrt(3/δ)", proof via
  (I_{m+2}/I_m)^2 = (m+2)^3/(m(m+3)^2) = 1 + x_m, x_m = (3m+8)/(m(m+3)^2) < 3/m^2,
  TV ≤ 2(1-(1+x_m)^{-1/2}) ≤ x_m, then δ ≤ x_m < 3/(D-3)^2.
* Manuscript (`practical-radial-lp.tex.txt`, lines 100-107): δ ≤ 8/(D-4) ⇒ D ≤ 4 + 8/δ,
  M_δ = ⌊4 + 8/δ⌋ + 1.

The probabilistic steps (spherical-lift comparator, mixing over the radius, the
Diaconis-Freedman projection theorem) are NOT formalized here; they enter only as the
hypothesis `δ ≤ x_m` (resp. `δ ≤ 8/(D-4)`). Everything else is proved.
-/

namespace GDT.Horizon

open Real

/-- `x_m` from the EJS proof. -/
noncomputable def xm (m : ℝ) : ℝ := (3 * m + 8) / (m * (m + 3) ^ 2)

/-- EJS: `(m+2)^3 / (m (m+3)^2) = 1 + x_m`. -/
theorem beta_ratio_identity (m : ℝ) (hm : 0 < m) :
    (m + 2) ^ 3 / (m * (m + 3) ^ 2) = 1 + xm m := by
  unfold xm
  have h1 : m * (m + 3) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- `I_m = sqrt m · B(1/2, m/2+1)`, written with `B(a,b) = Γ(a)Γ(b)/Γ(a+b)`. -/
noncomputable def Im (m : ℝ) : ℝ :=
  Real.sqrt m * (Real.Gamma (1/2) * Real.Gamma (m/2 + 1) / Real.Gamma (m/2 + 3/2))

/-- EJS beta recursion: `(I_{m+2}/I_m)^2 = (m+2)^3/(m(m+3)^2)`. -/
theorem beta_recursion (m : ℝ) (hm : 0 < m) :
    (Im (m + 2) / Im m) ^ 2 = (m + 2) ^ 3 / (m * (m + 3) ^ 2) := by
  unfold Im
  have hG1 : Real.Gamma ((m + 2) / 2 + 1) = (m/2 + 1) * Real.Gamma (m/2 + 1) := by
    rw [show (m + 2) / 2 + 1 = (m/2 + 1) + 1 by ring]
    exact Real.Gamma_add_one (by positivity)
  have hG2 : Real.Gamma ((m + 2) / 2 + 3/2) = (m/2 + 3/2) * Real.Gamma (m/2 + 3/2) := by
    rw [show (m + 2) / 2 + 3/2 = (m/2 + 3/2) + 1 by ring]
    exact Real.Gamma_add_one (by positivity)
  rw [hG1, hG2]
  have ha : 0 < Real.Gamma (m/2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hb : 0 < Real.Gamma (m/2 + 3/2) := Real.Gamma_pos_of_pos (by positivity)
  have hc : 0 < Real.Gamma (1/2) := Real.Gamma_pos_of_pos (by norm_num)
  have hs1 : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hs2 : 0 < Real.sqrt (m + 2) := Real.sqrt_pos.mpr (by linarith)
  have e1 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  have e2 : Real.sqrt (m + 2) ^ 2 = m + 2 := Real.sq_sqrt (by linarith)
  rw [div_pow]
  field_simp
  rw [e1, e2]
  ring

theorem Im_pos (m : ℝ) (hm : 0 < m) : 0 < Im m := by
  unfold Im
  have := Real.Gamma_pos_of_pos (by positivity : (0:ℝ) < m/2 + 1)
  have := Real.Gamma_pos_of_pos (by positivity : (0:ℝ) < m/2 + 3/2)
  have := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 1/2)
  have := Real.sqrt_pos.mpr hm
  positivity

/-- `I_m < I_{m+2}` (from the recursion; needed for the overlap comparison). -/
theorem Im_lt (m : ℝ) (hm : 0 < m) : Im m < Im (m + 2) := by
  have h := beta_recursion m hm
  rw [beta_ratio_identity m hm] at h
  have hx : 0 < xm m := by unfold xm; positivity
  have h0 := Im_pos m hm
  have h2 := Im_pos (m + 2) (by linarith)
  have hr : 1 < Im (m + 2) / Im m := by
    by_contra hc; push Not at hc
    have : (Im (m + 2) / Im m) ^ 2 ≤ 1 := by
      have hnn : 0 ≤ Im (m + 2) / Im m := by positivity
      nlinarith
    linarith
  rwa [lt_div_iff₀ h0, one_mul] at hr

/-- EJS: `x_m < 3/m^2` for `m > 0`. -/
theorem xm_lt (m : ℝ) (hm : 0 < m) : xm m < 3 / m ^ 2 := by
  unfold xm
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg m, hm]

/-- EJS: `2(1 - (1+x)^{-1/2}) ≤ x` for `x ≥ 0`. -/
theorem tv_bound (x : ℝ) (hx : 0 ≤ x) : 2 * (1 - 1 / Real.sqrt (1 + x)) ≤ x := by
  have hs1 : 1 ≤ Real.sqrt (1 + x) := Real.one_le_sqrt.mpr (by linarith)
  have hsq : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  set s := Real.sqrt (1 + x)
  have hpos : 0 < s := by linarith
  have key : 2 * (1 - 1 / s) = (2 * s - 2) / s := by field_simp
  rw [key, div_le_iff₀ hpos]
  nlinarith [sq_nonneg (s - 1), mul_nonneg (sq_nonneg (s - 1)) (by linarith : (0:ℝ) ≤ s + 2)]

/-- EJS: "(1-u/m)^m is increasing" (integer step). For `n ≥ 1`, `0 ≤ u ≤ n`:
`(1-u/n)^n ≤ (1-u/(n+1))^(n+1)`. Proved by Bernoulli's inequality, not by the paper's
log-derivative argument; the integer-step statement is all the proof uses (m vs m+2). -/
theorem one_sub_div_pow_mono (n : ℕ) (hn : 1 ≤ n) (u : ℝ) (hu0 : 0 ≤ u) (hun : u ≤ n) :
    (1 - u / n) ^ n ≤ (1 - u / (n + 1)) ^ (n + 1) := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  rcases eq_or_lt_of_le hun with h | h
  · -- u = n : left side is 0
    have : 1 - u / n = 0 := by rw [h]; field_simp; ring
    rw [this, zero_pow (by omega)]
    apply pow_nonneg
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  · set a := 1 - u / n with ha
    have hapos : 0 < a := by
      rw [ha, sub_pos, div_lt_one (by linarith)]; exact h
    set t := u / (n * (n + 1) * a) with ht
    have ht0 : 0 ≤ t := by positivity
    have hb : 1 - u / (n + 1) = a * (1 + t) := by
      rw [ht, ha]; field_simp; ring
    have bern := one_add_le_pow_of_two_add_nonneg (by linarith : (0:ℝ) ≤ 2 + t) (n + 1)
    have hkey : 1 + ((n + 1 : ℕ) : ℝ) * t = 1 / a := by
      rw [ht]; push_cast; field_simp
      rw [ha]; field_simp; ring
    rw [hb, mul_pow]
    rw [hkey] at bern
    calc a ^ n = a ^ (n + 1) * (1 / a) := by
            rw [pow_succ]; field_simp
      _ ≤ a ^ (n + 1) * (1 + t) ^ (n + 1) :=
            mul_le_mul_of_nonneg_left bern (by positivity)

/-- Positive-part form used for `q_m(x) = (1 - x^2/m)_+^{m/2}` (squared, `u = x^2`):
`(1-u/n)_+^n ≤ (1-u/(n+1))_+^(n+1)` for all `u ≥ 0`. Applying twice gives `q_m^2 ≤ q_{m+2}^2`,
hence `q_m ≤ q_{m+2}` (nonnegative square roots). -/
theorem pospart_pow_mono (n : ℕ) (hn : 1 ≤ n) (u : ℝ) (hu0 : 0 ≤ u) :
    (max (1 - u / n) 0) ^ n ≤ (max (1 - u / (n + 1)) 0) ^ (n + 1) := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  by_cases hun : u ≤ n
  · have h1 : max (1 - u / n) 0 = 1 - u / n := by
      apply max_eq_left; rw [sub_nonneg, div_le_one (by linarith)]; exact hun
    have h2 : max (1 - u / (n + 1)) 0 = 1 - u / (n + 1) := by
      apply max_eq_left; rw [sub_nonneg, div_le_one (by linarith)]; linarith
    rw [h1, h2]; exact one_sub_div_pow_mono n hn u hu0 hun
  · have h1 : max (1 - u / n) 0 = 0 := by
      apply max_eq_right; rw [sub_nonpos, one_le_div (by linarith)]; linarith
    rw [h1, zero_pow (by omega)]
    exact pow_nonneg (le_max_right _ _) _

theorem q_mono_two (m : ℕ) (hm : 1 ≤ m) (u : ℝ) (hu0 : 0 ≤ u) :
    (max (1 - u / m) 0) ^ m ≤ (max (1 - u / ((m + 2 : ℕ) : ℝ)) 0) ^ (m + 2) := by
  have h1 := pospart_pow_mono m hm u hu0
  have h2 := pospart_pow_mono (m + 1) (by omega) u hu0
  push_cast at h1 h2 ⊢
  calc _ ≤ _ := h1
    _ ≤ _ := by
      have : ((m:ℝ) + 1 + 1) = (m + 2) := by ring
      rw [this] at h2; exact h2

/-- EJS overlap step: "The overlap of the normalized densities is at least I_m/I_{m+2}, by
pointwise comparison with q_m/I_{m+2}. It follows that their full variation distance is at most
2(1-I_m/I_{m+2})". Abstract form: probability densities `p, q` with `min(p,q) ≥ c·p` pointwise
satisfy `∫|p - q| ≤ 2(1 - c)` (full-variation convention `∫|dP - dQ|`). -/
theorem overlap_tv (p q : ℝ → ℝ) (hp : MeasureTheory.Integrable p)
    (hq : MeasureTheory.Integrable q) (hp1 : ∫ x, p x = 1) (hq1 : ∫ x, q x = 1) (c : ℝ)
    (hmin : ∀ x, c * p x ≤ min (p x) (q x)) :
    ∫ x, |p x - q x| ≤ 2 * (1 - c) := by
  have hmint : MeasureTheory.Integrable (fun x => min (p x) (q x)) := hp.inf hq
  have habs : ∀ x, |p x - q x| = p x + q x - 2 * min (p x) (q x) := by
    intro x
    rcases le_total (p x) (q x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  simp_rw [habs]
  have hpq : MeasureTheory.Integrable (fun x => p x + q x) := hp.add hq
  rw [MeasureTheory.integral_sub hpq (hmint.const_mul 2),
    MeasureTheory.integral_add hp hq, MeasureTheory.integral_const_mul, hp1, hq1]
  have : c * 1 ≤ ∫ x, min (p x) (q x) := by
    rw [← hp1, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono (hp.const_mul c) hmint hmin
  linarith

/-- Pointwise comparison used in `overlap_tv`: if `0 ≤ q_m ≤ q_{m+2}` and `0 < I_m ≤ I_{m+2}`,
then `min(q_m/I_m, q_{m+2}/I_{m+2}) ≥ (I_m/I_{m+2})·(q_m/I_m)`. -/
theorem overlap_pointwise (a b Ia Ib : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hIa : 0 < Ia)
    (hIab : Ia ≤ Ib) : (Ia / Ib) * (a / Ia) ≤ min (a / Ia) (b / Ib) := by
  have hIb : 0 < Ib := lt_of_lt_of_le hIa hIab
  have e : (Ia / Ib) * (a / Ia) = a / Ib := by field_simp
  rw [e]
  apply le_min
  · exact div_le_div_of_nonneg_left ha hIa hIab
  · exact div_le_div_of_nonneg_right hab hIb.le

/-- `q_m(x) = (1 - x^2/m)_+^{m/2}`, written as `sqrt((1 - x^2/m)_+^m)` (equal for a
nonnegative base). -/
noncomputable def qm (m : ℕ) (x : ℝ) : ℝ := Real.sqrt ((max (1 - x ^ 2 / m) 0) ^ m)

theorem qm_mono (m : ℕ) (hm : 1 ≤ m) (x : ℝ) : qm m x ≤ qm (m + 2) x := by
  unfold qm
  apply Real.sqrt_le_sqrt
  exact q_mono_two m hm (x ^ 2) (sq_nonneg x)

/-- **EJS sphere-coordinate step, assembled.** For `m ≥ 1`, if `I_m` and `I_{m+2}` are the
normalizing integrals of `q_m`, `q_{m+2}` (the Beta integral, a hypothesis here), then the
normalized densities satisfy `∫ |q_m/I_m - q_{m+2}/I_{m+2}| ≤ x_m`. -/
theorem sphere_step_tv (m : ℕ) (hm : 1 ≤ m)
    (hi0 : MeasureTheory.Integrable (qm m)) (hi2 : MeasureTheory.Integrable (qm (m + 2)))
    (hI0 : ∫ x, qm m x = Im m) (hI2 : ∫ x, qm (m + 2) x = Im ((m:ℝ) + 2)) :
    ∫ x, |qm m x / Im m - qm (m + 2) x / Im ((m:ℝ) + 2)| ≤ xm m := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have h0 := Im_pos m hmR
  have h2 := Im_pos ((m:ℝ) + 2) (by linarith)
  have hlt := Im_lt m hmR
  have hp1 : ∫ x, qm m x / Im m = 1 := by
    rw [MeasureTheory.integral_div, hI0, div_self h0.ne']
  have hq1 : ∫ x, qm (m + 2) x / Im ((m:ℝ) + 2) = 1 := by
    rw [MeasureTheory.integral_div, hI2, div_self h2.ne']
  have hov := overlap_tv (fun x => qm m x / Im m) (fun x => qm (m + 2) x / Im ((m:ℝ) + 2))
    (hi0.div_const _) (hi2.div_const _) hp1 hq1 (Im m / Im ((m:ℝ) + 2))
    (fun x => overlap_pointwise _ _ _ _ (Real.sqrt_nonneg _) (qm_mono m hm x) h0 hlt.le)
  refine le_trans hov ?_
  -- I_m / I_{m+2} = 1/sqrt(1 + x_m)
  have hrec := beta_recursion m hmR
  rw [beta_ratio_identity m hmR] at hrec
  have hx : 0 ≤ xm m := by unfold xm; positivity
  have hsq : Im ((m:ℝ) + 2) / Im m = Real.sqrt (1 + xm m) := by
    rw [← hrec, Real.sqrt_sq (by positivity)]
  have hc : Im m / Im ((m:ℝ) + 2) = 1 / Real.sqrt (1 + xm m) := by
    rw [← hsq]; field_simp
  rw [hc]
  exact tv_bound _ hx

/-! ### Finite form of separation (1) in the EJS radial-LP section
"If a finite signed configuration with Σ|w_i| ≤ 1 satisfies Q_k ≤ -δ, then ‖k-g‖∞ ≥ δ for every
bounded radial positive-definite profile g in dimension d. Indeed Q_g ≥ 0 and
|Q_g - Q_k| ≤ ‖k-g‖∞." Here a Gram form is `Q_K(w) = Σ_i Σ_j w_i w_j K i j` for the kernel
matrix `K i j = k(|x_i - x_j|)` of any configuration; `ε` is any uniform bound on `|k - g|`. -/

def gramForm {n : ℕ} (K : Fin n → Fin n → ℝ) (w : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * K i j

theorem gram_diff_le {n : ℕ} (K G : Fin n → Fin n → ℝ) (w : Fin n → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hKG : ∀ i j, |K i j - G i j| ≤ ε) (hw : ∑ i, |w i| ≤ 1) :
    |gramForm G w - gramForm K w| ≤ ε := by
  have hdiff : gramForm G w - gramForm K w = ∑ i, ∑ j, w i * w j * (G i j - K i j) := by
    simp only [gramForm, ← Finset.sum_sub_distrib, mul_sub]
  rw [hdiff]
  have hS0 : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  calc |∑ i, ∑ j, w i * w j * (G i j - K i j)|
      ≤ ∑ i, |∑ j, w i * w j * (G i j - K i j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |w i * w j * (G i j - K i j)| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |w i| * |w j| * ε := by
        apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
        rw [abs_mul, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [abs_sub_comm]; exact hKG i j
    _ = ε * ((∑ i, |w i|) * (∑ j, |w j|)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ ε * 1 := by
        apply mul_le_mul_of_nonneg_left _ hε
        nlinarith
    _ = ε := mul_one ε

/-- Separation (1): if `Q_k(w) ≤ -δ`, `Σ|w_i| ≤ 1`, the comparator form is nonnegative
(`Q_g(w) ≥ 0`, positive definiteness of `g` in the tested dimension) and `|k - g| ≤ ε` on the
configuration, then `δ ≤ ε`. -/
theorem margin_le_sup_dist {n : ℕ} (K G : Fin n → Fin n → ℝ) (w : Fin n → ℝ) (ε δ : ℝ)
    (hε : 0 ≤ ε) (hKG : ∀ i j, |K i j - G i j| ≤ ε) (hw : ∑ i, |w i| ≤ 1)
    (hQk : gramForm K w ≤ -δ) (hQg : 0 ≤ gramForm G w) : δ ≤ ε := by
  have h := gram_diff_le K G w ε hε hKG hw
  have := (abs_le.mp h).2
  linarith

/-! ### The horizon conclusion -/

/-- EJS last step: `δ < 3/(D-3)^2` with `D > 3` gives `D < 3 + sqrt(3/δ)`. -/
theorem lt_of_delta_lt (D δ : ℝ) (hD : 3 < D) (hδ : 0 < δ) (h : δ < 3 / (D - 3) ^ 2) :
    D < 3 + Real.sqrt (3 / δ) := by
  have hm : 0 < D - 3 := by linarith
  have h2 : (D - 3) ^ 2 < 3 / δ := by
    rw [lt_div_iff₀ hδ]
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have h3 : D - 3 < Real.sqrt (3 / δ) := by
    rw [← Real.sqrt_sq hm.le]
    exact Real.sqrt_lt_sqrt (by positivity) h2
  linarith

/-- **EJS horizon (Theorem E), conditional form.** For a finite capacity `D` (a natural number)
and margin `δ > 0`: if `D ≥ 4` and the analytic comparison step supplies `δ ≤ x_{D-3}`, then
`D < 3 + sqrt(3/δ)`; for `D ≤ 3` this holds outright. -/
theorem ejs_horizon (D : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hcomp : 4 ≤ D → δ ≤ xm ((D : ℝ) - 3)) :
    (D : ℝ) < 3 + Real.sqrt (3 / δ) := by
  by_cases hD : 4 ≤ D
  · have hDR : (4:ℝ) ≤ D := by exact_mod_cast hD
    have hm : 0 < (D : ℝ) - 3 := by linarith
    exact lt_of_delta_lt D δ (by linarith) hδ (lt_of_le_of_lt (hcomp hD) (xm_lt _ hm))
  · have hDR : (D : ℝ) ≤ 3 := by
      have : D ≤ 3 := by omega
      exact_mod_cast this
    have : 0 < Real.sqrt (3 / δ) := Real.sqrt_pos.mpr (by positivity)
    linarith

/-- EJS integer stopping rule. With `e = 2^{-j}`, `δ/128 < e ≤ δ/64`, and `z` the least natural
number with `64 z^2 ≥ 3·2^j`, `M = 3 + z` satisfies `3 + sqrt(3/δ) ≤ M` and
`M < 4 + sqrt(6/δ)` (the paper's `M = O(δ^{-1/2})`). -/
theorem ejs_stopping_rule (j z : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (he1 : δ / 128 < (2:ℝ)⁻¹ ^ j) (he2 : (2:ℝ)⁻¹ ^ j ≤ δ / 64)
    (hz : 3 * 2 ^ j ≤ 64 * z ^ 2) (hzmin : ∀ y : ℕ, 3 * 2 ^ j ≤ 64 * y ^ 2 → z ≤ y) :
    3 + Real.sqrt (3 / δ) ≤ ((3 + z : ℕ) : ℝ) ∧ ((3 + z : ℕ) : ℝ) < 4 + Real.sqrt (6 / δ) := by
  have hpow : (2:ℝ)⁻¹ ^ j * (2:ℝ) ^ j = 1 := by
    rw [← mul_pow]; norm_num
  have h2pos : (0:ℝ) < 2 ^ j := by positivity
  have hzR : (3:ℝ) * 2 ^ j ≤ 64 * (z:ℝ) ^ 2 := by exact_mod_cast hz
  constructor
  · push_cast
    have h1 : 3 / δ ≤ (z:ℝ) ^ 2 := by
      rw [div_le_iff₀ hδ]
      -- 3 ≤ z^2 δ, using 64·2^{-j} ≤ δ and 3·2^j ≤ 64 z^2
      have : (64:ℝ) * (2:ℝ)⁻¹ ^ j ≤ δ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (z:ℝ)), hpow]
    have := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (Nat.cast_nonneg z)] at this
    linarith
  · push_cast
    rcases Nat.eq_zero_or_pos z with h0 | hpos
    · rw [h0]; push_cast
      have : 0 < Real.sqrt (6 / δ) := Real.sqrt_pos.mpr (by positivity)
      linarith
    · have hlt : ¬ (3 * 2 ^ j ≤ 64 * (z - 1) ^ 2) := fun h => by
        have := hzmin (z - 1) h; omega
      have hlt' : 64 * (z - 1) ^ 2 < 3 * 2 ^ j := by omega
      have hz1 : ((z - 1 : ℕ) : ℝ) = (z:ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hltR : (64:ℝ) * ((z:ℝ) - 1) ^ 2 < 3 * 2 ^ j := by
        rw [← hz1]; exact_mod_cast hlt'
      -- 3·2^j < 384/δ because 2^{-j} > δ/128
      have h3 : (3:ℝ) * 2 ^ j < 384 / δ := by
        rw [lt_div_iff₀ hδ]
        nlinarith [mul_lt_mul_of_pos_left he1 h2pos, hpow]
      have h4 : ((z:ℝ) - 1) ^ 2 < 6 / δ := by
        have : (64:ℝ) * ((z:ℝ) - 1) ^ 2 < 384 / δ := lt_trans hltR h3
        have e : (384:ℝ) / δ = 64 * (6 / δ) := by ring
        rw [e] at this; linarith
      have hz1pos : 0 ≤ (z:ℝ) - 1 := by
        have : (1:ℝ) ≤ z := by exact_mod_cast hpos
        linarith
      have := Real.sqrt_lt_sqrt (sq_nonneg _) h4
      rw [Real.sqrt_sq hz1pos] at this
      linarith

/-- Manuscript horizon: for `D ≥ 5`, `δ ≤ 8/(D-4)` (Diaconis-Freedman comparator, a hypothesis
here) gives `D ≤ 4 + 8/δ`; for `D ≤ 4` this is immediate. -/
theorem manuscript_horizon (D : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hcomp : 5 ≤ D → δ ≤ 8 / ((D : ℝ) - 4)) : (D : ℝ) ≤ 4 + 8 / δ := by
  by_cases hD : 5 ≤ D
  · have hDR : (5:ℝ) ≤ D := by exact_mod_cast hD
    have h := hcomp hD
    rw [le_div_iff₀ (by linarith)] at h
    rw [show (D:ℝ) = 4 + (D - 4) by ring]
    have : (D:ℝ) - 4 ≤ 8 / δ := by rw [le_div_iff₀ hδ]; linarith
    linarith
  · have : (D:ℝ) ≤ 4 := by
      have : D ≤ 4 := by omega
      exact_mod_cast this
    have : 0 < 8 / δ := by positivity
    linarith

/-- Manuscript cap: every finite label is strictly below `M_δ = ⌊4 + 8/δ⌋ + 1`. -/
theorem manuscript_cap (D : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hcomp : 5 ≤ D → δ ≤ 8 / ((D : ℝ) - 4)) : D < ⌊4 + 8 / δ⌋₊ + 1 := by
  have h := manuscript_horizon D δ hδ hcomp
  have : D ≤ ⌊4 + 8 / δ⌋₊ := Nat.le_floor h
  omega

/-- The two horizons are consistent: `3 + sqrt(3/δ) < 4 + 8/δ` for every `δ > 0`,
so the EJS bound is strictly sharper. -/
theorem ejs_sharper (δ : ℝ) (hδ : 0 < δ) : 3 + Real.sqrt (3 / δ) < 4 + 8 / δ := by
  set t := Real.sqrt (3 / δ)
  have ht : t ^ 2 = 3 / δ := Real.sq_sqrt (by positivity)
  have h8 : 8 / δ = (8/3) * t ^ 2 := by rw [ht]; ring
  rw [h8]
  nlinarith [sq_nonneg (t - 3/16)]

end GDT.Horizon

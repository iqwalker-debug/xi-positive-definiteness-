import Mathlib
import GDTVerify.Horizon

/-!
# Margins of a 5.1 sequence vanish; K ≥ 4 anchor; elementary 18/δ horizon

Sources (Ian Walker):
* GENESIS-Connections §5-6 (4 Dec), as recorded in map.md (NG-Conn): "Margins of a 5.1 sequence
  vanish since |Q_f(μ) - Q_γ(μ)| ≤ ‖f - γ‖_1 (Gaussian side is admissible in every dimension)".
* Unified manuscript (`text/a9f9fcf4.txt` l. 285-288): "If K ≥ 4 ... For a Gaussian scale
  mixture X = VZ ... matching the second and fourth Gaussian moments forces EV⁴ = (EV²)². Thus V²
  is constant and the infinite-capacity law in this class is the reference Gaussian."
* Unified manuscript (`text/a9f9fcf4.txt` l. 280-283): "full variation at most
  2(e^{9/(2d)} − 1) ≤ 18/d ... uses e^x ≤ (1 − x)^{-1} for 0 ≤ x ≤ 1/2 ... finite separated
  capacity is also at most 18/δ for 0 < δ ≤ 1, with d < 9 immediate."
-/

namespace GDT.Margin

open MeasureTheory Real

/-- Cosine transform `k_f(r) = ∫ cos(r x) f(x) dx` (the radial characteristic function). -/
noncomputable def kf (f : ℝ → ℝ) (r : ℝ) : ℝ := ∫ x, Real.cos (r * x) * f x

/-- `|k_f(r) - k_g(r)| ≤ ‖f - g‖_1`. -/
theorem kf_diff_le (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g) (r : ℝ) :
    |kf f r - kf g r| ≤ ∫ x, |f x - g x| := by
  have hcf : Integrable (fun x => Real.cos (r * x) * f x) :=
    hf.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall
      (fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
  have hcg : Integrable (fun x => Real.cos (r * x) * g x) :=
    hg.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall
      (fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
  unfold kf
  rw [← integral_sub hcf hcg]
  calc |∫ x, (Real.cos (r * x) * f x - Real.cos (r * x) * g x)|
      ≤ ∫ x, |Real.cos (r * x) * f x - Real.cos (r * x) * g x| := by
        rw [← Real.norm_eq_abs]
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun x => Real.cos (r * x) * f x - Real.cos (r * x) * g x)
    _ ≤ ∫ x, |f x - g x| := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
        · exact (hf.sub hg).abs
        · refine Filter.Eventually.of_forall (fun x => ?_)
          show |Real.cos (r * x) * f x - Real.cos (r * x) * g x| ≤ |f x - g x|
          rw [← mul_sub, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

/-- **Margins vanish (Connections §5-6).** For any configuration `x_i` and weights with
`Σ|w_i| ≤ 1`: if the Gaussian-side form is nonnegative (admissible comparator) and `f` has a
form of value `≤ -δ`, then `δ ≤ ‖f - g‖_1`. Hence along `‖f_n - γ‖_1 → 0` every guaranteed
margin tends to 0. -/
theorem margin_le_L1 {n : ℕ} (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g)
    (x : Fin n → ℝ) (w : Fin n → ℝ) (δ : ℝ) (hw : ∑ i, |w i| ≤ 1)
    (hQf : GDT.Horizon.gramForm (fun i j => kf f |x i - x j|) w ≤ -δ)
    (hQg : 0 ≤ GDT.Horizon.gramForm (fun i j => kf g |x i - x j|) w) :
    δ ≤ ∫ t, |f t - g t| :=
  GDT.Horizon.margin_le_sup_dist _ _ w _ δ (integral_nonneg (fun _ => abs_nonneg _))
    (fun _ _ => kf_diff_le f g hf hg _) hw hQf hQg

/-- **K ≥ 4 anchor (variance step).** If a scale law `ν` for `V²` (values `v ≥ 0`) has
`E V² = s` and `E V⁴ = s²` (second and fourth Gaussian moments matched: `E X² = E V²`,
`E X⁴ = 3 E V⁴` for `X = V Z`), then `V² = s` almost surely. The representation of an
infinite-capacity law as a Gaussian scale mixture (Schoenberg) is not formalized. -/
theorem scale_constant (ν : Measure ℝ) [IsProbabilityMeasure ν] (s : ℝ)
    (h1 : Integrable (fun v => v) ν) (h2 : Integrable (fun v => v ^ 2) ν)
    (hm1 : ∫ v, v ∂ν = s) (hm2 : ∫ v, v ^ 2 ∂ν = s ^ 2) :
    ∀ᵐ v ∂ν, v = s := by
  have hint : Integrable (fun v => (v - s) ^ 2) ν := by
    have : (fun v : ℝ => (v - s) ^ 2) = fun v => v ^ 2 - 2 * s * v + s ^ 2 := by
      funext v; ring
    rw [this]
    exact (h2.sub (h1.const_mul (2 * s))).add (integrable_const _)
  have hzero : ∫ v, (v - s) ^ 2 ∂ν = 0 := by
    have : (fun v : ℝ => (v - s) ^ 2) = fun v => v ^ 2 - 2 * s * v + s ^ 2 := by
      funext v; ring
    rw [this]
    have ha : Integrable (fun v : ℝ => v ^ 2 - 2 * s * v) ν := h2.sub (h1.const_mul (2 * s))
    rw [integral_add ha (integrable_const _)]
    have hb : ∫ v, (v ^ 2 - 2 * s * v) ∂ν = s ^ 2 - 2 * s * s := by
      rw [integral_sub h2 (h1.const_mul (2 * s)), integral_const_mul, hm1, hm2]
    rw [hb]
    simp; ring
  have := (integral_eq_zero_iff_of_nonneg (fun v => sq_nonneg (v - s)) hint).mp hzero
  filter_upwards [this] with v hv
  simp at hv
  linarith [hv]

/-- `e^x ≤ (1 - x)⁻¹` for `0 ≤ x < 1`, then `2(e^{9/(2d)} - 1) ≤ 18/d` for `d ≥ 9`. -/
theorem tv_eighteen (d : ℝ) (hd : 9 ≤ d) : 2 * (Real.exp (9 / (2 * d)) - 1) ≤ 18 / d := by
  set x := 9 / (2 * d) with hx
  have hdpos : 0 < d := by linarith
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ (by positivity)]; linarith
  have hexp : Real.exp x ≤ 1 / (1 - x) := by
    have h := Real.add_one_le_exp (-x)
    rw [le_div_iff₀ (by linarith)]
    have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  have h2 : 1 / (1 - x) - 1 ≤ 2 * x := by
    rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  have h18 : 18 / d = 4 * x := by rw [hx]; field_simp; ring
  rw [h18]; linarith

/-- Elementary horizon: `δ ≤ 18/d` for `d ≥ 9` and `0 < δ ≤ 1` give `d ≤ 18/δ`
(the `d < 9` case is immediate since `18/δ ≥ 18`). -/
theorem horizon_eighteen (d δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hcomp : 9 ≤ d → δ ≤ 18 / d) : d ≤ 18 / δ := by
  by_cases hd : 9 ≤ d
  · have h := hcomp hd
    rw [le_div_iff₀ (by linarith)] at h
    rw [le_div_iff₀ hδ]; linarith
  · have : 18 ≤ 18 / δ := by rw [le_div_iff₀ hδ]; linarith
    linarith

end GDT.Margin

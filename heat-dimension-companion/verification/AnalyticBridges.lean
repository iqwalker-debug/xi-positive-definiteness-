import HeatChecks
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace HeatChecks

/-- Integrating a continuous nonnegative radial spectrum along a line gives
a strictly positive marginal if the spectrum is strictly positive on a tail. -/
theorem positive_line_marginal (h : ℝ → ℝ) (R s : ℝ) (hc : Continuous h)
    (hn : ∀ r ≥ 0, 0 ≤ h r) (ht : ∀ r ≥ R, 0 < h r)
    (hi : Integrable fun t : ℝ => h (Real.sqrt (s^2+t^2))) :
    0 < ∫ t : ℝ, h (Real.sqrt (s^2+t^2)) := by
  apply integral_pos_of_integrable_nonneg_nonzero (x := R)
    (hc.comp (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))) hi
  · intro t; exact hn _ (Real.sqrt_nonneg _)
  · exact (ht _ (Real.le_sqrt_of_sq_le (by change R^2 ≤ s^2+R^2; nlinarith [sq_nonneg s]))).ne'

private theorem admits_increase (f : ℝ × ℝ → ℝ) (l R : ℝ) (hf : Continuous f)
    (hp : ∀ r ≥ 0, 0 < f (l,r)) (ht : ∀ᶠ t in 𝓝 l, ∀ r ≥ R, 0 < f (t,r)) :
    ∃ t > l, ∀ r ≥ 0, 0 < f (t,r) := by
  have h := positive_persists f l R hf hp ht
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨l+ε/2, by linarith, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
  linarith

/-- Strict separation once the projected spectrum and the lower-dimensional
admission upper bound have been identified. -/
theorem projected_separation (f : ℝ × ℝ → ℝ) (h : ℝ → ℝ) (l E R S : ℝ)
    (hf : Continuous f) (hc : Continuous h) (hn : ∀ r ≥ 0, 0 ≤ h r)
    (ht : ∀ r ≥ S, 0 < h r) (hi : ∀ s ≥ 0, Integrable fun t : ℝ => h (Real.sqrt (s^2+t^2)))
    (hm : ∀ s ≥ 0, f (l,s) = ∫ t : ℝ, h (Real.sqrt (s^2+t^2)))
    (hu : ∀ᶠ t in 𝓝 l, ∀ r ≥ R, 0 < f (t,r))
    (bound : ∀ t, (∀ r ≥ 0, 0 ≤ f (t,r)) → t ≤ E) : l < E := by
  have hp (s : ℝ) (hs : 0 ≤ s) : 0 < f (l,s) := by
    rw [hm s hs]
    exact positive_line_marginal h S s hc hn ht (hi s hs)
  obtain ⟨t,hlt,hp'⟩ := admits_increase f l R hf hp hu
  exact hlt.trans_le (bound t fun r hr => (hp' r hr).le)

/-- A genuine finite-radius zero at a maximal admissible parameter. -/
theorem endpoint_contact (f : ℝ × ℝ → ℝ) (E R : ℝ) (hf : Continuous f)
    (hn : ∀ r ≥ 0, 0 ≤ f (E,r)) (ht : ∀ᶠ t in 𝓝 E, ∀ r ≥ R, 0 < f (t,r))
    (bound : ∀ t, (∀ r ≥ 0, 0 ≤ f (t,r)) → t ≤ E) :
    ∃ r ≥ 0, f (E,r) = 0 := by
  by_contra! h
  obtain ⟨t,hgt,hp⟩ := admits_increase f E R hf
    (fun r hr => lt_of_le_of_ne (hn r hr) (Ne.symm (h r hr))) ht
  exact hgt.not_ge (bound t fun r hr => (hp r hr).le)

/-- A finite positive Laplace measure puts positive mass on a bounded-above
set, forcing an exponential lower bound. The measure may live on all of ℝ. -/
theorem laplace_lower (μ : Measure ℝ) [IsFiniteMeasure μ] (hne : μ ≠ 0)
    (hi : ∀ x ≥ (0:ℝ), Integrable (fun t : ℝ => Real.exp (-t*x)) μ) :
    ∃ N : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ x ≥ (0:ℝ),
      c ≤ Real.exp ((N:ℝ)*x) * ∫ t : ℝ, Real.exp (-t*x) ∂μ := by
  have hu : (⋃ n : ℕ, Iic (n:ℝ)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_ge x
    exact mem_iUnion.mpr ⟨n,hn⟩
  have hu' : μ (⋃ n : ℕ, Iic (n:ℝ)) ≠ 0 := by rwa [hu, Measure.measure_univ_ne_zero]
  obtain ⟨n,hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hu'
  refine ⟨n, μ.real (Iic (n:ℝ)), ENNReal.toReal_pos hn.ne' (measure_ne_top _ _), ?_⟩
  intro x hx
  have low := setIntegral_ge_of_const_le (μ := μ) (s := Iic (n:ℝ))
      (c := Real.exp (-(n:ℝ)*x)) measurableSet_Iic (measure_ne_top _ _)
      (fun t ht => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) hx))
      (hi x hx).integrableOn
  have all := setIntegral_le_integral (s := Iic (n:ℝ)) (hi x hx)
      (Eventually.of_forall fun t => (Real.exp_pos (-t*x)).le)
  have h := mul_le_mul_of_nonneg_left (low.trans all) (Real.exp_pos ((n:ℝ)*x)).le
  rwa [smul_eq_mul, mul_comm (μ.real _) _, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul] at h

theorem no_superexp_laplace (μ : Measure ℝ) [IsFiniteMeasure μ] (hne : μ ≠ 0)
    (g : ℝ → ℝ) (hi : ∀ x ≥ (0:ℝ), Integrable (fun t : ℝ => Real.exp (-t*x)) μ)
    (hrep : ∀ x ≥ (0:ℝ), g x = ∫ t : ℝ, Real.exp (-t*x) ∂μ)
    (hdec : ∀ M : ℝ, 0 < M → Tendsto (fun x => Real.exp (M*x)*g x) atTop (𝓝 0)) : False := by
  obtain ⟨n,c,hc,h⟩ := laplace_lower μ hne hi
  have lim := (hdec ((n:ℝ)+1) (by positivity)).eventually_lt_const hc
  obtain ⟨x,hx,small⟩ := ((eventually_ge_atTop (0:ℝ)).and lim).exists
  have big := h x hx
  rw [← hrep x hx] at big
  have pos : 0 < g x := by
    by_contra! hneg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg)) (hc.trans_le big)
  have step := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (show (n:ℝ)*x ≤ ((n:ℝ)+1)*x by linarith)) pos.le
  linarith

end HeatChecks
#print axioms HeatChecks.positive_line_marginal
#print axioms HeatChecks.no_superexp_laplace

#print axioms HeatChecks.projected_separation
#print axioms HeatChecks.endpoint_contact

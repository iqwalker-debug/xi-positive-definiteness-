import XiCoexistence

/-!
# The Riemann hypothesis puts `0` in the real-zero set `B`

`entireNumerator 0` is entire, and on the real axis it is half of the completed xi function on
the critical line (`completedXi_eq_phi_cosine`). By the identity theorem the two agree on all of
`ℂ`, so a zero of `entireNumerator 0` is a nontrivial zero of `riemannZeta`.

The statement is conditional on Mathlib's `RiemannHypothesis`; nothing here proves it.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open GenesisTidalMellin

namespace XiCoexistence

private theorem norm_cexp_le (w : ℂ) : ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr (Complex.re_le_norm w)

theorem norm_ccos_le (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := by
  have h1 := norm_cexp_le (w * Complex.I)
  have h2 := norm_cexp_le (-w * Complex.I)
  rw [norm_mul, Complex.norm_I, mul_one] at h1
  rw [norm_mul, Complex.norm_I, mul_one, norm_neg] at h2
  rw [Complex.cos, norm_div]
  have h3 := norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))
  have h4 : ‖(2:ℂ)‖ = 2 := by simp
  rw [h4, div_le_iff₀ (by norm_num)]
  linarith

theorem norm_csin_le (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp ‖w‖ := by
  have h1 := norm_cexp_le (w * Complex.I)
  have h2 := norm_cexp_le (-w * Complex.I)
  rw [norm_mul, Complex.norm_I, mul_one] at h1
  rw [norm_mul, Complex.norm_I, mul_one, norm_neg] at h2
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
  have h3 := norm_sub_le (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))
  have h4 : ‖(2:ℂ)‖ = 2 := by simp
  rw [h4, div_le_iff₀ (by norm_num)]
  linarith

/-- Gaussian decay of the theta weight, from the bound on the weight tilted by `3`. -/
theorem phi_decay {C : ℝ} (hC : ∀ r > 0, ‖positiveWeight 3 r‖ ≤ C * Real.exp (-r))
    {r : ℝ} (hr : 0 < r) : |phi r| ≤ C * Real.exp (-r - 3*r^2) := by
  have h := hC r hr
  rw [positiveWeight, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at h
  have he : Real.exp (-r - 3*r^2) = Real.exp (-r) * (Real.exp (3*r^2))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
  rw [he, ← mul_assoc, le_mul_inv_iff₀ (Real.exp_pos _)]
  linarith

theorem decay_const_nonneg {C : ℝ} (hC : ∀ r > 0, ‖positiveWeight 3 r‖ ≤ C * Real.exp (-r)) :
    0 ≤ C := by
  have h := (norm_nonneg _).trans (hC 1 one_pos)
  exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)

/-- The weight against an exponential of rate `K` is dominated by a decaying exponential. -/
theorem weight_exp_le {C : ℝ} (hC : ∀ r > 0, ‖positiveWeight 3 r‖ ≤ C * Real.exp (-r))
    (K : ℝ) {r : ℝ} (hr : 0 < r) :
    |phi r| * Real.exp (K*r) ≤ C * Real.exp (K^2/12) * Real.exp (-r) := by
  have hC0 := decay_const_nonneg hC
  calc |phi r| * Real.exp (K*r)
      ≤ (C * Real.exp (-r - 3*r^2)) * Real.exp (K*r) :=
        mul_le_mul_of_nonneg_right (phi_decay hC hr) (Real.exp_pos _).le
    _ = C * Real.exp (K*r - 3*r^2 + -r) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ C * Real.exp (K^2/12 + -r) := by
        apply mul_le_mul_of_nonneg_left _ hC0
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg (r - K/6)]
    _ = C * Real.exp (K^2/12) * Real.exp (-r) := by rw [Real.exp_add]; ring

theorem entire_differentiable {C : ℝ}
    (hC : ∀ r > 0, ‖positiveWeight 3 r‖ ≤ C * Real.exp (-r)) (hphi : Continuous phi) :
    Differentiable ℂ (entireNumerator 0) := by
  have hC0 := decay_const_nonneg hC
  have hw (r : ℝ) : positiveWeight 0 r = phi r := by simp [positiveWeight]
  intro z₀
  set K : ℝ := ‖z₀‖ + 1 with hK
  let F : ℂ → ℝ → ℂ := fun z r => (positiveWeight 0 r : ℂ) * Complex.cos (z*r)
  let F' : ℂ → ℝ → ℂ := fun z r => (positiveWeight 0 r : ℂ) * (-Complex.sin (z*r) * r)
  let bound : ℝ → ℝ := fun r => C * Real.exp (K^2/12) * (2 * Real.exp (-(1/2) * r))
  have hcontF (z : ℂ) : Continuous (F z) := by
    have : Continuous fun r : ℝ => (positiveWeight 0 r : ℂ) := by
      simp_rw [hw]; exact Complex.continuous_ofReal.comp hphi
    exact this.mul (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal))
  have hcontF' (z : ℂ) : Continuous (F' z) := by
    have : Continuous fun r : ℝ => (positiveWeight 0 r : ℂ) := by
      simp_rw [hw]; exact Complex.continuous_ofReal.comp hphi
    exact this.mul (((Complex.continuous_sin.comp
      (continuous_const.mul Complex.continuous_ofReal)).neg).mul Complex.continuous_ofReal)
  have hbound_int : Integrable bound (volume.restrict (Ioi (0:ℝ))) :=
    ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0:ℝ) < 1/2)).const_mul 2).const_mul _
  have hnormzr (z : ℂ) {r : ℝ} (hr : 0 < r) : ‖z * (r:ℂ)‖ = ‖z‖ * r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hF_int : Integrable (F z₀) (volume.restrict (Ioi (0:ℝ))) := by
    refine Integrable.mono' (g := fun r => C * Real.exp (‖z₀‖^2/12) * Real.exp (-r))
      ?_ (hcontF z₀).aestronglyMeasurable ?_
    · have := (exp_neg_integrableOn_Ioi 0 one_pos).const_mul (C * Real.exp (‖z₀‖^2/12))
      simpa using this
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr' : 0 < r := hr
      calc ‖F z₀ r‖ = |phi r| * ‖Complex.cos (z₀*r)‖ := by
            simp only [F, norm_mul, hw, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |phi r| * Real.exp (‖z₀‖*r) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact (norm_ccos_le _).trans_eq (by rw [hnormzr z₀ hr'])
        _ ≤ _ := weight_exp_le hC ‖z₀‖ hr'
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0:ℝ))) (F := F) (F' := F') (x₀ := z₀) (bound := bound)
    (s := Metric.ball z₀ 1) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (hcontF z).aestronglyMeasurable) hF_int
    (hcontF' z₀).aestronglyMeasurable ?_ hbound_int ?_
  · have hd : HasDerivAt (entireNumerator 0)
        (2 * ∫ r in Ioi (0:ℝ), F' z₀ r) z₀ := key.2.const_mul 2
    exact hd.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr z hz
    have hr' : 0 < r := hr
    have hzK : ‖z‖ ≤ K := by
      have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
      have h2 := norm_le_norm_add_norm_sub' z z₀
      linarith
    have hr2 : r ≤ 2 * Real.exp ((1/2) * r) := by
      have := Real.add_one_le_exp ((1/2) * r)
      linarith
    calc ‖F' z r‖ = |phi r| * ‖Complex.sin (z*r)‖ * r := by
          simp only [F', norm_mul, norm_neg, hw, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hr']
          ring
      _ ≤ |phi r| * Real.exp (K*r) * r := by
          apply mul_le_mul_of_nonneg_right _ hr'.le
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          refine (norm_csin_le _).trans ?_
          rw [hnormzr z hr']
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzK hr'.le)
      _ ≤ (C * Real.exp (K^2/12) * Real.exp (-r)) * r :=
          mul_le_mul_of_nonneg_right (weight_exp_le hC K hr') hr'.le
      _ ≤ (C * Real.exp (K^2/12) * Real.exp (-r)) * (2 * Real.exp ((1/2) * r)) :=
          mul_le_mul_of_nonneg_left hr2
            (mul_nonneg (mul_nonneg hC0 (Real.exp_pos _).le) (Real.exp_pos _).le)
      _ = bound r := by
          simp only [bound]
          have : Real.exp (-r) * Real.exp ((1/2) * r) = Real.exp (-(1/2) * r) := by
            rw [← Real.exp_add]; ring_nf
          rw [← this]; ring
  · filter_upwards with r z _
    have h1 : HasDerivAt (fun z : ℂ => z * (r:ℂ)) (r:ℂ) z := by
      simpa using (hasDerivAt_id z).mul_const (r:ℂ)
    have h2 := (Complex.hasDerivAt_cos (z * r)).comp z h1
    exact h2.const_mul _

/-- The completed xi function along the rotated critical line is twice the cosine numerator. -/
theorem xi_eq_entire {C : ℝ}
    (hC : ∀ r > 0, ‖positiveWeight 3 r‖ ≤ C * Real.exp (-r)) (hphi : Continuous phi) (z : ℂ) :
    GenesisTidal.completedXi (1/2 + z * Complex.I) = 2 * entireNumerator 0 z := by
  have hf : Differentiable ℂ fun z : ℂ => GenesisTidal.completedXi (1/2 + z * Complex.I) := by
    unfold GenesisTidal.completedXi
    have hl : Differentiable ℂ fun z : ℂ => (1/2 : ℂ) + z * Complex.I :=
      (differentiable_const _).add (differentiable_id.mul_const _)
    have hz := differentiable_completedZeta₀.comp hl
    exact (((hl.mul (hl.sub_const 1)).mul hz).add_const 1).div_const 2
  have hg : Differentiable ℂ fun z : ℂ => 2 * entireNumerator 0 z :=
    (entire_differentiable hC hphi).const_mul 2
  have hreal (t : ℝ) : GenesisTidal.completedXi (1/2 + (t:ℂ) * Complex.I) =
      2 * entireNumerator 0 (t:ℂ) := by
    have h := completedXi_eq_phi_cosine t
    rw [criticalPoint] at h
    rw [GenesisTidal.completedXi, h, entire_on_real]
    simp only [numerator, positiveWeight, zero_mul, Real.exp_zero, one_mul]
    push_cast
    ring
  have hfreq : ∃ᶠ w in 𝓝[≠] (0:ℂ), GenesisTidal.completedXi (1/2 + w * Complex.I) =
      2 * entireNumerator 0 w := by
    have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
      have := (Complex.continuous_ofReal.continuousWithinAt (s := {0}ᶜ) (x := (0:ℝ))).tendsto_nhdsWithin
        (t := {0}ᶜ) (fun t (ht : t ≠ 0) => by simpa using ht)
      simpa using this
    exact ht.frequently (Eventually.of_forall hreal).frequently
  exact congrFun (AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
    (fun w _ => hf.analyticAt w) (fun w _ => hg.analyticAt w) hfreq) z

/-- Under the Riemann hypothesis every zero of the undeformed numerator is real. -/
theorem zero_mem_B_of_riemannHypothesis {C : ℝ}
    (hC : ∀ r > 0, ‖positiveWeight 3 r‖ ≤ C * Real.exp (-r)) (hphi : Continuous phi)
    (RH : RiemannHypothesis) : (0:ℝ) ∈ B := by
  intro z hz
  have hxi : GenesisTidal.completedXi (1/2 + z * Complex.I) = 0 := by
    rw [xi_eq_entire hC hphi, hz, mul_zero]
  set s : ℂ := 1/2 + z * Complex.I with hs
  have h0 : s ≠ 0 := by
    intro h; rw [h] at hxi; simp [GenesisTidal.completedXi] at hxi
  have h1 : s ≠ 1 := by
    intro h; rw [h] at hxi; simp [GenesisTidal.completedXi] at hxi
  rw [GenesisTidal.completedXi_eq s h0 h1] at hxi
  have hΛ : completedRiemannZeta s = 0 := by
    have := hxi
    simpa [h0, sub_ne_zero.mpr h1] using this
  have hζ : riemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero h0, hΛ, zero_div]
  have hre : s.re = 1/2 := by
    refine RH s hζ ?_ h1
    rintro ⟨n, hn⟩
    have hne : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hΛ' : completedRiemannZeta (1 - s) = 0 := by rw [completedRiemannZeta_one_sub]; exact hΛ
    have hζ' : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero hne, hΛ', zero_div]
    have hre1 : 1 ≤ (1 - s).re := by
      rw [hn]
      simp
      positivity
    exact riemannZeta_ne_zero_of_one_le_re hre1 hζ'
  have : s.re = 1/2 - z.im := by simp [hs]; ring
  linarith

/-- The Riemann hypothesis places the undeformed parameter in the real-zero set. -/
theorem zero_mem_B_of_RH (RH : RiemannHypothesis) : (0:ℝ) ∈ B := by
  obtain ⟨C, hC⟩ := positiveWeight_three_decay
  exact zero_mem_B_of_riemannHypothesis hC phi_continuous RH

/-- Under the Riemann hypothesis, positive definiteness at `0` in dimension `d` is coexistence. -/
theorem zero_mem_coexistence_of_RH (RH : RiemannHypothesis) {d : ℕ} (hA : (0:ℝ) ∈ A d) :
    (0:ℝ) ∈ A d ∩ B :=
  ⟨hA, zero_mem_B_of_RH RH⟩

/-- Under the Riemann hypothesis and the Paper I cutoff, the undeformed parameter lies in the
coexistence set exactly in dimensions at most nine. The hypothesis `hcut` is the conclusion of
`GenesisTidalMellin.exact_cutoff_of_arb`, which rests on the Arb certificates of Paper I. -/
theorem zero_coexistence_iff (RH : RiemannHypothesis)
    (hcut : ∀ d : ℕ, GenesisFormalV4.RadialPSD (E d) GenesisTidal.criticalXiProfile ↔ d ≤ 9)
    (d : ℕ) : (0:ℝ) ∈ A d ∩ B ↔ d ≤ 9 := by
  have hA : (0:ℝ) ∈ A d ↔ d ≤ 9 := by
    change GenesisFormalV4.RadialPSD (E d) (F 0) ↔ _
    rw [zero_profile]
    exact hcut d
  exact ⟨fun h => hA.mp h.1, fun h => ⟨hA.mpr h, zero_mem_B_of_RH RH⟩⟩

/-- The dimension cutoff with the two-sided de Bruijn--Newman threshold replaced by the Riemann
hypothesis and the one-sided statement that no negative parameter has only real zeros. -/
theorem cutoff_of_RH (RH : RiemannHypothesis) (hneg : B ⊆ Ici 0)
    (h8 : GenesisD9Coverage.Sound 320 (p 8) GenesisD9Coverage.near256)
    (hm : GenesisD9Coverage.Sound 320 N GenesisD9Coverage.middle256)
    (upper9 : A 9 ⊆ Iic 1)
    (cert : D10Moments)
    {d : ℕ} (_hd : 1 ≤ d) : (A d ∩ B).Nonempty ↔ d ≤ 9 := by
  have restrictDim {a b : ℕ} (hab : a ≤ b) {s : ℝ} (h : s ∈ A b) : s ∈ A a :=
    GenesisFormalV5.euclideanPSD_lower (F s) hab h
  constructor
  · rintro ⟨s, ha, hb⟩
    by_contra h
    have hs : 0 ≤ s := hneg hb
    have ten := restrictDim (a := 10) (by omega) ha
    have capped : s ≤ 1 := upper9 (restrictDim (by decide : 9 ≤ 10) ten)
    exact d10_failure capped ((d10_integral_of_moments cert ⟨hs,capped⟩).trans_lt (by linarith)) ten
  · intro h
    have h9 : (0:ℝ) ∈ A 9 := by
      change GenesisFormalV4.RadialPSD (E 9) (F 0)
      rw [zero_profile]
      exact d9_of_arb_cells h8 hm
    exact ⟨0, restrictDim h h9, zero_mem_B_of_RH RH⟩

#print axioms zero_mem_B_of_RH
#print axioms zero_mem_coexistence_of_RH
#print axioms zero_coexistence_iff
#print axioms cutoff_of_RH
end XiCoexistence

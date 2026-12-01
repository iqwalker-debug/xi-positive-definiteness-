import XiStrict
import XiMoment

/-!
# One-moment exclusion for the normalized Xi kernel

Replaces the 739 Arb shell hypotheses of `strict_cutoff_of_arb` by the single
moment hypothesis ∫₀^∞ r⁹ F(r) dr < 0, certified externally by Arb (verification/arb/certify_m9.py).
The averaging and moment lemmas are general (any dimension, any
probability measure); `realPositiveKernel` is Paper I's `KernelPSD`.
-/

noncomputable section
namespace GenesisXiMoment

/-- Same predicate as Paper IX's `realPositiveKernel`. -/
abbrev realPositiveKernel {X : Type*} (K : X → X → ℝ) : Prop := GenesisFormalV4.KernelPSD K

section NecessityAveraging
open MeasureTheory ProbabilityTheory Filter

-- Lap 4 (step A). Averaging: a bounded, jointly measurable kernel that is
-- positive definite in the finite-sum sense integrates to a nonnegative
-- double integral against any probability measure. Proof: integrate the
-- all-ones quadratic form over n independent samples (Measure.pi); the
-- diagonal contributes n·D, the off-diagonal pairs n(n-1)·I, so
-- I ≥ -D/(n-1) for every n, hence I ≥ 0. Fully general X and μ.
theorem realPositiveKernel_double_integral_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (k : X → X → ℝ)
    (hk : realPositiveKernel k) (hkm : Measurable (Function.uncurry k))
    (M : ℝ) (hkb : ∀ x y, |k x y| ≤ M) :
    0 ≤ ∫ p : X × X, k p.1 p.2 ∂(μ.prod μ) := by
  set I := ∫ p : X × X, k p.1 p.2 ∂(μ.prod μ) with hIdef
  set D := ∫ x : X, k x x ∂μ with hDdef
  have key : ∀ n : ℕ, 0 ≤ (n : ℝ) * D + ((n : ℝ) * n - n) * I := by
    intro n
    let P : Measure (Fin n → X) := Measure.pi (fun _ : Fin n => μ)
    have hev : ∀ i : Fin n, Measurable (fun ω : Fin n → X => ω i) :=
      fun i => measurable_pi_apply i
    have hm : ∀ i j : Fin n, Measurable (fun ω : Fin n → X => k (ω i) (ω j)) :=
      fun i j => by
        have h := hkm.comp ((hev i).prodMk (hev j))
        exact h
    have hint : ∀ i j : Fin n, Integrable (fun ω : Fin n → X => k (ω i) (ω j)) P := by
      intro i j
      refine Integrable.of_bound (hm i j).aestronglyMeasurable M
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]
      exact hkb _ _
    have hmi : ∀ i : Fin n, P.map (fun ω : Fin n → X => ω i) = μ := fun i =>
      (measurePreserving_eval (μ := fun _ : Fin n => μ) i).map_eq
    have hterm : ∀ i j : Fin n,
        (∫ ω, k (ω i) (ω j) ∂P) = if i = j then D else I := by
      intro i j
      split_ifs with hij
      · subst hij
        have hsm : AEStronglyMeasurable (fun x : X => k x x)
            (P.map (fun ω : Fin n → X => ω i)) :=
          (hkm.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable
        have h1 : (∫ ω, k (ω i) (ω i) ∂P) =
            ∫ x, k x x ∂(P.map (fun ω : Fin n → X => ω i)) :=
          (integral_map (hev i).aemeasurable hsm).symm
        rw [h1, hmi i]
      · have hind : IndepFun (fun ω : Fin n → X => ω i) (fun ω => ω j) P :=
          (iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ (x : X) => x)
            (fun _ => aemeasurable_id)).indepFun hij
        have hpair : P.map (fun ω : Fin n → X => (ω i, ω j)) = μ.prod μ := by
          rw [(indepFun_iff_map_prod_eq_prod_map_map (hev i).aemeasurable
            (hev j).aemeasurable).1 hind, hmi i, hmi j]
        have hsm : AEStronglyMeasurable (fun p : X × X => k p.1 p.2)
            (P.map (fun ω : Fin n → X => (ω i, ω j))) := hkm.aestronglyMeasurable
        have h1 : (∫ ω, k (ω i) (ω j) ∂P) =
            ∫ p, k p.1 p.2 ∂(P.map (fun ω : Fin n → X => (ω i, ω j))) :=
          (integral_map ((hev i).prodMk (hev j)).aemeasurable hsm).symm
        rw [h1, hpair]
    have hpt : ∀ ω : Fin n → X, 0 ≤ ∑ i, ∑ j, k (ω i) (ω j) := by
      intro ω
      have h := hk n ω (fun _ => 1)
      simpa using h
    have hnn : 0 ≤ ∫ ω, ∑ i, ∑ j, k (ω i) (ω j) ∂P := integral_nonneg hpt
    have hsplit : (∫ ω, ∑ i, ∑ j, k (ω i) (ω j) ∂P) =
        ∑ i : Fin n, ∑ j : Fin n, (if i = j then D else I) := by
      rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finset_sum _ (fun j _ => hint i j)]
      apply Finset.sum_congr rfl
      intro j _
      exact hterm i j
    have hrow : ∀ i : Fin n, ∑ j : Fin n, (if i = j then D else I) =
        (n : ℝ) * I + (D - I) := by
      intro i
      have hite : ∀ j : Fin n, (if i = j then D else I) =
          I + (if i = j then D - I else 0) := by
        intro j
        split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun j _ => hite j), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _), nsmul_eq_mul]
    have htot : ∑ i : Fin n, ∑ j : Fin n, (if i = j then D else I) =
        (n : ℝ) * D + ((n : ℝ) * n - n) * I := by
      rw [Finset.sum_congr rfl (fun i _ => hrow i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [← htot, ← hsplit]
    exact hnn
  by_contra hneg
  have hI : I < 0 := lt_of_not_ge hneg
  obtain ⟨m, hm⟩ := exists_nat_gt (D / (-I))
  have hpos : (0 : ℝ) < -I := by linarith
  have hm' : D < (m : ℝ) * (-I) := by rwa [div_lt_iff₀ hpos] at hm
  have h := key (m + 2)
  push_cast at h
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_pos (show (0 : ℝ) < (m : ℝ) + 2 by linarith)
    (show (0 : ℝ) < -(D + ((m : ℝ) + 1) * I) by nlinarith)]

#print axioms realPositiveKernel_double_integral_nonneg
end NecessityAveraging

section IntegralNonnegOfPSD
open MeasureTheory ProbabilityTheory Filter Metric Set Module
open scoped Topology ENNReal

-- Lap 5. Two-point test: an even PSD difference kernel is bounded by its value at 0.
theorem psd_abs_le_zero {V : Type*} [AddCommGroup V] (φ : V → ℝ)
    (heven : ∀ z, φ (-z) = φ z)
    (hpsd : realPositiveKernel (fun x y : V => φ (x - y))) (z : V) : |φ z| ≤ φ 0 := by
  have h1 := hpsd 2 ![0, z] ![1, 1]
  have h2 := hpsd 2 ![0, z] ![1, -1]
  simp [Fin.sum_univ_two, heven] at h1 h2
  rw [abs_le]
  constructor <;> linarith

-- Volume of a Euclidean ball in real form.
theorem volume_real_ball_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure V).real (ball (0 : V) r) =
      r ^ finrank ℝ V * (volume : Measure V).real (ball (0 : V) 1) := by
  rw [measureReal_def, Measure.addHaar_ball _ _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def]

-- Lap 5 main lemma. A continuous, integrable, even function whose difference
-- kernel is positive semidefinite (finite real Gram forms) has nonnegative
-- integral. Proof: averaging lemma for the uniform law on the ball B_L,
-- shear change of variables, then dominated convergence as L → ∞.
set_option maxHeartbeats 1600000 in
theorem integral_nonneg_of_psd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (φ : V → ℝ) (hc : Continuous φ) (hi : Integrable φ)
    (heven : ∀ z, φ (-z) = φ z)
    (hpsd : realPositiveKernel (fun x y : V => φ (x - y))) :
    0 ≤ ∫ z, φ z := by
  have hb := psd_abs_le_zero φ heven hpsd
  have hv1 : 0 < (volume : Measure V).real (ball (0 : V) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hcpos : ∀ L : ℝ, 0 < L → 0 < (volume : Measure V).real (ball (0 : V) L) := by
    intro L hL
    rw [volume_real_ball_eq L hL.le]
    positivity
  have hind : ∀ L : ℝ, Integrable ((ball (0 : V) L).indicator (fun _ => (1 : ℝ))) :=
    fun L => (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hindm : ∀ L : ℝ, Measurable ((ball (0 : V) L).indicator (fun _ => (1 : ℝ))) :=
    fun L => measurable_const.indicator measurableSet_ball
  have hind_nn : ∀ (L : ℝ) (x : V), 0 ≤ (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) x :=
    fun L x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  -- shear integrand
  have hHint : ∀ L : ℝ, Integrable (fun p : V × V => φ p.1 *
      ((ball (0 : V) L).indicator (fun _ => (1 : ℝ)) (p.1 + p.2) *
        (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) p.2))
      ((volume : Measure V).prod volume) := by
    intro L
    refine (hi.norm.mul_prod (hind L)).mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hm : Measurable (fun p : V × V => φ p.1 *
          ((ball (0 : V) L).indicator (fun _ => (1 : ℝ)) (p.1 + p.2) *
            (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) p.2)) :=
        (hc.measurable.comp measurable_fst).mul
          (((hindm L).comp (measurable_fst.add measurable_snd)).mul
            ((hindm L).comp measurable_snd))
      exact hm.aestronglyMeasurable
    · by_cases h1 : p.1 + p.2 ∈ ball (0 : V) L <;> by_cases h2 : p.2 ∈ ball (0 : V) L <;>
        simp [h1, h2]
  -- Step 1: for every L > 0 the shear integral is nonnegative.
  have step1 : ∀ L : ℝ, 0 < L → 0 ≤ ∫ p : V × V, φ p.1 *
      ((ball (0 : V) L).indicator (fun _ => (1 : ℝ)) (p.1 + p.2) *
        (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) p.2)
      ∂((volume : Measure V).prod volume) := by
    intro L hL
    have hs : MeasurableSet (ball (0 : V) L) := measurableSet_ball
    have hpos : (volume : Measure V) (ball (0 : V) L) ≠ 0 := (measure_ball_pos _ _ hL).ne'
    have hfin : (volume : Measure V) (ball (0 : V) L) ≠ ∞ := measure_ball_lt_top.ne
    haveI := cond_isProbabilityMeasure_of_finite hpos hfin
    have hkm : Measurable (Function.uncurry fun x y : V => φ (x - y)) := by
      have h := hc.measurable.comp (measurable_fst.sub measurable_snd)
      exact h
    have hA := realPositiveKernel_double_integral_nonneg
      ((volume : Measure V)[|ball (0 : V) L])
      (fun x y : V => φ (x - y)) hpsd hkm (φ 0) (fun x y => hb (x - y))
    beta_reduce at hA
    have e : ((volume : Measure V)[|ball (0 : V) L]).prod
          ((volume : Measure V)[|ball (0 : V) L]) =
        (((volume : Measure V) (ball (0 : V) L))⁻¹ *
            ((volume : Measure V) (ball (0 : V) L))⁻¹) •
          (((volume : Measure V).prod volume).restrict (ball (0 : V) L ×ˢ ball (0 : V) L)) := by
      rw [← Measure.prod_restrict]
      simp only [ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right,
        smul_smul]
    have hc0 : 0 < (((volume : Measure V) (ball (0 : V) L))⁻¹ *
        ((volume : Measure V) (ball (0 : V) L))⁻¹).toReal :=
      ENNReal.toReal_pos (mul_ne_zero (ENNReal.inv_ne_zero.2 hfin) (ENNReal.inv_ne_zero.2 hfin))
        (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hpos) (ENNReal.inv_ne_top.2 hpos))
    rw [e, integral_smul_measure, smul_eq_mul] at hA
    have hJ := (mul_nonneg_iff_of_pos_left hc0).mp hA
    rw [← integral_indicator (hs.prod hs)] at hJ
    have hmp := measurePreserving_sub_prod (μ := (volume : Measure V)) (ν := (volume : Measure V))
    have hemeas : Measurable (fun z : V × V => (z.1 - z.2, z.2)) :=
      (measurable_fst.sub measurable_snd).prodMk measurable_snd
    have hshear : (∫ p : V × V, φ p.1 *
        ((ball (0 : V) L).indicator (fun _ => (1 : ℝ)) (p.1 + p.2) *
          (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) p.2)
        ∂((volume : Measure V).prod volume)) =
        ∫ p : V × V, (ball (0 : V) L ×ˢ ball (0 : V) L).indicator
          (fun p : V × V => φ (p.1 - p.2)) p ∂((volume : Measure V).prod volume) := by
      have hsm : AEStronglyMeasurable (fun p : V × V => φ p.1 *
          ((ball (0 : V) L).indicator (fun _ => (1 : ℝ)) (p.1 + p.2) *
            (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) p.2))
          (Measure.map (fun z : V × V => (z.1 - z.2, z.2))
            ((volume : Measure V).prod volume)) := by
        rw [hmp.map_eq]
        exact (hHint L).aestronglyMeasurable
      have h1 := integral_map hemeas.aemeasurable hsm
      rw [hmp.map_eq] at h1
      rw [h1]
      apply integral_congr_ae
      filter_upwards [] with p
      rcases p with ⟨x, y⟩
      simp only [sub_add_cancel]
      by_cases hx : x ∈ ball (0 : V) L <;> by_cases hy : y ∈ ball (0 : V) L <;>
        simp [Set.indicator, hx, hy]
    rw [hshear]
    exact hJ
  -- Step 2: dominated convergence.
  have hFn : ∀ (L : ℝ) (z : V),
      ((volume : Measure V).real (ball (0 : V) L))⁻¹ *
        (∫ y : V, φ z * ((ball (0 : V) L).indicator (fun _ => (1 : ℝ)) (z + y) *
          (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) y)) =
      φ z * (((volume : Measure V).real (ball (0 : V) L))⁻¹ *
        ∫ y : V, (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) (z + y) *
          (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) y) := by
    intro L z
    rw [integral_const_mul]
    ring
  have hwint : ∀ (L : ℝ) (z : V), Integrable (fun y : V =>
      (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) (z + y) *
        (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) y) := by
    intro L z
    refine (hind L).mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (((hindm L).comp (measurable_const.add measurable_id)).mul
        (hindm L)).aestronglyMeasurable
    · by_cases h1 : z + y ∈ ball (0 : V) L <;> by_cases h2 : y ∈ ball (0 : V) L <;>
        simp [h1, h2]
  have hw_nn : ∀ (L : ℝ) (z : V), 0 ≤ ∫ y : V,
      (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) (z + y) *
        (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) y :=
    fun L z => integral_nonneg fun y => mul_nonneg (hind_nn L _) (hind_nn L _)
  have hw_le : ∀ (L : ℝ) (z : V), (∫ y : V,
      (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) (z + y) *
        (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) y) ≤
      (volume : Measure V).real (ball (0 : V) L) := by
    intro L z
    have h := integral_mono (hwint L z) (hind L) (fun y => by
      by_cases h1 : z + y ∈ ball (0 : V) L <;> by_cases h2 : y ∈ ball (0 : V) L <;>
        simp [h1, h2])
    rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one] at h
    exact h
  have hw_ge : ∀ (L : ℝ) (z : V), ‖z‖ ≤ L →
      (volume : Measure V).real (ball (0 : V) (L - ‖z‖)) ≤ ∫ y : V,
        (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) (z + y) *
          (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) y := by
    intro L z hz
    have h := integral_mono (hind (L - ‖z‖)) (hwint L z) (fun y => by
      by_cases h : y ∈ ball (0 : V) (L - ‖z‖)
      · have hy : y ∈ ball (0 : V) L := by
          rw [mem_ball_zero_iff] at h ⊢
          linarith [norm_nonneg z]
        have hzy : z + y ∈ ball (0 : V) L := by
          rw [mem_ball_zero_iff] at h ⊢
          linarith [norm_add_le z y]
        simp [h, hy, hzy]
      · simp only [Set.indicator_of_notMem h]
        exact mul_nonneg (hind_nn L _) (hind_nn L _))
    rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one] at h
    exact h
  have hr : ∀ z : V, Tendsto (fun L : ℝ => ((volume : Measure V).real (ball (0 : V) L))⁻¹ *
      ∫ y : V, (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) (z + y) *
        (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) y) atTop (𝓝 1) := by
    intro z
    set a := ‖z‖ with ha
    have hlow : Tendsto (fun L : ℝ => ((L - a) / L) ^ finrank ℝ V) atTop (𝓝 1) := by
      have h0 : Tendsto (fun L : ℝ => 1 - a / L) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at h0
      have h1 : Tendsto (fun L : ℝ => (L - a) / L) atTop (𝓝 1) := by
        refine h0.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with L hL
        rw [sub_div, div_self hL.ne']
      simpa using h1.pow (finrank ℝ V)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (a + 1)] with L hL
      have hL0 : 0 < L := by linarith [norm_nonneg z]
      have hLa : 0 ≤ L - a := by linarith
      have key : ((L - a) / L) ^ finrank ℝ V =
          ((volume : Measure V).real (ball (0 : V) L))⁻¹ *
            (volume : Measure V).real (ball (0 : V) (L - a)) := by
        rw [volume_real_ball_eq L hL0.le, volume_real_ball_eq (L - a) hLa, div_pow]
        field_simp
      rw [key]
      exact mul_le_mul_of_nonneg_left (hw_ge L z (by linarith)) (inv_nonneg.2 measureReal_nonneg)
    · filter_upwards [eventually_gt_atTop 0] with L hL
      calc ((volume : Measure V).real (ball (0 : V) L))⁻¹ * _
          ≤ ((volume : Measure V).real (ball (0 : V) L))⁻¹ *
              (volume : Measure V).real (ball (0 : V) L) :=
            mul_le_mul_of_nonneg_left (hw_le L z) (inv_nonneg.2 measureReal_nonneg)
        _ = 1 := inv_mul_cancel₀ (hcpos L hL).ne'
  have step2 : Tendsto (fun L : ℝ => ∫ z : V,
      ((volume : Measure V).real (ball (0 : V) L))⁻¹ *
        (∫ y : V, φ z * ((ball (0 : V) L).indicator (fun _ => (1 : ℝ)) (z + y) *
          (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) y))) atTop (𝓝 (∫ z, φ z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖φ z‖)
      (Eventually.of_forall fun L => ?_) ?_ hi.norm (Eventually.of_forall fun z => ?_)
    · have h := (hHint L).integral_prod_left
      exact h.aestronglyMeasurable.const_mul _
    · filter_upwards [eventually_gt_atTop 0] with L hL
      refine Eventually.of_forall fun z => ?_
      rw [hFn L z, norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.2 measureReal_nonneg)
        (hw_nn L z))]
      calc ((volume : Measure V).real (ball (0 : V) L))⁻¹ * _
          ≤ ((volume : Measure V).real (ball (0 : V) L))⁻¹ *
              (volume : Measure V).real (ball (0 : V) L) :=
            mul_le_mul_of_nonneg_left (hw_le L z) (inv_nonneg.2 measureReal_nonneg)
        _ = 1 := inv_mul_cancel₀ (hcpos L hL).ne'
    · have h := (tendsto_const_nhds (x := φ z)).mul (hr z)
      rw [mul_one] at h
      exact h.congr fun L => (hFn L z).symm
  have hstep : ∀ L : ℝ, 0 < L → 0 ≤ ∫ z : V,
      ((volume : Measure V).real (ball (0 : V) L))⁻¹ *
        (∫ y : V, φ z * ((ball (0 : V) L).indicator (fun _ => (1 : ℝ)) (z + y) *
          (ball (0 : V) L).indicator (fun _ => (1 : ℝ)) y)) := by
    intro L hL
    rw [integral_const_mul]
    have h := integral_prod _ (hHint L)
    simp only at h
    rw [← h]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (step1 L hL)
  exact ge_of_tendsto step2 ((eventually_gt_atTop 0).mono fun L hL => hstep L hL)

-- Radial corollary via Mathlib polar coordinates: PSD in V forces the
-- (dim V − 1)-th radial moment of the profile to be nonnegative.
theorem radial_moment_nonneg_of_psd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (F : ℝ → ℝ) (hc : Continuous F) (hi : Integrable (fun z : V => F ‖z‖))
    (hpsd : realPositiveKernel (fun x y : V => F (dist x y))) :
    0 ≤ ∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ V - 1) * F r := by
  have h := integral_nonneg_of_psd (fun z : V => F ‖z‖) (hc.comp continuous_norm) hi
    (fun z => by simp only [norm_neg]) (by
      intro n p a
      have := hpsd n p a
      simpa [dist_eq_norm] using this)
  beta_reduce at h
  rw [integral_fun_norm_addHaar (volume : Measure V) F] at h
  simp only [nsmul_eq_mul, smul_eq_mul] at h
  have hn : (0 : ℝ) < finrank ℝ V := by exact_mod_cast Module.finrank_pos
  have hv : 0 < (volume : Measure V).real (ball (0 : V) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have h1 := (mul_nonneg_iff_of_pos_left hn).mp h
  exact (mul_nonneg_iff_of_pos_left hv).mp h1

-- Exclusion from a single moment: a negative (dim V − 1)-th radial moment
-- rules out positive semidefiniteness on V.
theorem not_psd_of_negative_radial_moment {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] (F : ℝ → ℝ) (hc : Continuous F) (hi : Integrable (fun z : V => F ‖z‖))
    (hneg : ∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ V - 1) * F r < 0) :
    ¬ realPositiveKernel (fun x y : V => F (dist x y)) :=
  fun h => absurd (radial_moment_nonneg_of_psd F hc hi h) (not_le.mpr hneg)

#print axioms psd_abs_le_zero
#print axioms volume_real_ball_eq
#print axioms integral_nonneg_of_psd
#print axioms radial_moment_nonneg_of_psd
#print axioms not_psd_of_negative_radial_moment
end IntegralNonnegOfPSD

open MeasureTheory Set Module in
/-- d = 10 exclusion from one moment inequality. -/
theorem xi_not_radialPSD_d10_of_moment
    (hneg : ∫ r in Ioi (0:ℝ), r ^ 9 * GenesisTidal.criticalXiProfile r < 0) :
    ¬ GenesisFormalV4.RadialPSD (EuclideanSpace ℝ (Fin 10)) GenesisTidal.criticalXiProfile := by
  have h := not_psd_of_negative_radial_moment (V := EuclideanSpace ℝ (Fin 10))
    GenesisTidal.criticalXiProfile profile_cont profile_integrable_E10
    (by simpa [finrank_euclideanSpace_fin] using hneg)
  exact h

open MeasureTheory Set in
/-- Exact cutoff with one external numerical hypothesis (instead of 739). -/
theorem strict_cutoff_of_moment
    (hneg : ∫ r in Ioi (0:ℝ), r ^ 9 * GenesisTidal.criticalXiProfile r < 0) (d : ℕ) :
    (d ≤ 9 → GenesisTidalMellin.StrictRadial d GenesisTidal.criticalXiProfile) ∧
    (10 ≤ d → ¬ GenesisFormalV4.RadialPSD (GenesisTidalMellin.E d)
      GenesisTidal.criticalXiProfile) :=
  ⟨GenesisTidalMellin.strict_d9.lower, fun hd =>
    GenesisFormalV5.euclideanPSD_higher_failure _ hd (xi_not_radialPSD_d10_of_moment hneg)⟩

#print axioms xi_not_radialPSD_d10_of_moment
#print axioms strict_cutoff_of_moment

end GenesisXiMoment

import ThetaJets
import AxiomDraft

/-!
# Continuity, decay and ℝ¹⁰ integrability of the normalized Xi profile

Step 1 of the one-moment d = 10 exclusion. Uses Paper I's exact identity
`completedXi_eq_phi_cosine` (Ξ as the cosine transform of the theta density φ)
and integrates by parts twelve times, using that the odd jets of φ vanish at 0.
No numerical input.
-/

noncomputable section
open Filter Set MeasureTheory Module
open scoped Topology

namespace GenesisXiMoment
open GenesisTidalMellin

/-- Cosine transform of the theta density. -/
def C (t : ℝ) : ℝ := ∫ r in Ioi (0:ℝ), phi r * Real.cos (t * r)

theorem p_int (j : ℕ) : IntegrableOn (p j) (Ioi 0) := thetaSeries_integrableOn (Q j)

/-- Two integrations by parts on (0, ∞). -/
theorem ibp_two (u0 u1 u2 : ℝ → ℝ) (t : ℝ) (ht : t ≠ 0)
    (d0 : ∀ r, HasDerivAt u0 (u1 r) r) (d1 : ∀ r, HasDerivAt u1 (u2 r) r)
    (z1 : u1 0 = 0) (l0 : Tendsto u0 atTop (𝓝 0)) (l1 : Tendsto u1 atTop (𝓝 0))
    (i0 : IntegrableOn u0 (Ioi 0)) (i1 : IntegrableOn u1 (Ioi 0))
    (i2 : IntegrableOn u2 (Ioi 0)) :
    ∫ r in Ioi (0:ℝ), u0 r * Real.cos (t * r) =
      -(t ^ 2)⁻¹ * ∫ r in Ioi (0:ℝ), u2 r * Real.cos (t * r) := by
  have c0 : Continuous u0 := continuous_iff_continuousAt.2 fun r => (d0 r).continuousAt
  have c1 : Continuous u1 := continuous_iff_continuousAt.2 fun r => (d1 r).continuousAt
  have ib : ∀ (u b : ℝ → ℝ) (c : ℝ), IntegrableOn u (Ioi 0) → Continuous b →
      (∀ r, ‖b r‖ ≤ c) → IntegrableOn (fun r => u r * b r) (Ioi 0) :=
    fun u b c hu hb hc => hu.mul_bdd (c := c) hb.aestronglyMeasurable (ae_of_all _ hc)
  have cs : Continuous (fun r : ℝ => Real.sin (t * r)) := by fun_prop
  have cc : Continuous (fun r : ℝ => Real.cos (t * r)) := by fun_prop
  have cv : Continuous (fun r : ℝ => t⁻¹ * Real.sin (t * r)) := by fun_prop
  have cw : Continuous (fun r : ℝ => -t⁻¹ * Real.cos (t * r)) := by fun_prop
  have bs : ∀ r : ℝ, ‖t⁻¹ * Real.sin (t * r)‖ ≤ |t⁻¹| := fun r => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have bc : ∀ r : ℝ, ‖-t⁻¹ * Real.cos (t * r)‖ ≤ |t⁻¹| := fun r => by
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have b1c : ∀ r : ℝ, ‖Real.cos (t * r)‖ ≤ 1 := fun r => by
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have b1s : ∀ r : ℝ, ‖Real.sin (t * r)‖ ≤ 1 := fun r => by
    rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have dv : ∀ r, HasDerivAt (fun r => t⁻¹ * Real.sin (t * r)) (Real.cos (t * r)) r := by
    intro r
    have h := ((hasDerivAt_id' r).const_mul t).sin.const_mul t⁻¹
    exact h.congr_deriv (by field_simp)
  have dw : ∀ r, HasDerivAt (fun r => -t⁻¹ * Real.cos (t * r)) (Real.sin (t * r)) r := by
    intro r
    have h := ((hasDerivAt_id' r).const_mul t).cos.const_mul (-t⁻¹)
    exact h.congr_deriv (by field_simp)
  -- first integration by parts
  have ha := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0)
    (u := u0) (v := fun r => t⁻¹ * Real.sin (t * r)) (u' := u1)
    (v' := fun r => Real.cos (t * r)) (fun x _ => d0 x) (fun x _ => dv x)
    (ib u0 _ 1 i0 cc b1c) (ib u1 _ |t⁻¹| i1 cv bs)
    (by
      have h : Tendsto (u0 * fun r => t⁻¹ * Real.sin (t * r)) (𝓝[>] (0:ℝ))
          (𝓝 ((u0 * fun r => t⁻¹ * Real.sin (t * r)) 0)) :=
        ((c0.mul cv).tendsto 0).mono_left nhdsWithin_le_nhds
      simp only [Pi.mul_apply, mul_zero, Real.sin_zero] at h
      exact h)
    (l0.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨|t⁻¹|, fun r => bs r⟩))
  -- second integration by parts
  have hb := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0)
    (u := u1) (v := fun r => -t⁻¹ * Real.cos (t * r)) (u' := u2)
    (v' := fun r => Real.sin (t * r)) (fun x _ => d1 x) (fun x _ => dw x)
    (ib u1 _ 1 i1 cs b1s) (ib u2 _ |t⁻¹| i2 cw bc)
    (by
      have h : Tendsto (u1 * fun r => -t⁻¹ * Real.cos (t * r)) (𝓝[>] (0:ℝ))
          (𝓝 ((u1 * fun r => -t⁻¹ * Real.cos (t * r)) 0)) :=
        ((c1.mul cw).tendsto 0).mono_left nhdsWithin_le_nhds
      simp only [Pi.mul_apply, z1, zero_mul] at h
      exact h)
    (l1.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨|t⁻¹|, fun r => bc r⟩))
  have e1 : (∫ r in Ioi (0:ℝ), u1 r * (t⁻¹ * Real.sin (t * r))) =
      t⁻¹ * ∫ r in Ioi (0:ℝ), u1 r * Real.sin (t * r) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only
    ring
  have e2 : (∫ r in Ioi (0:ℝ), u2 r * (-t⁻¹ * Real.cos (t * r))) =
      -t⁻¹ * ∫ r in Ioi (0:ℝ), u2 r * Real.cos (t * r) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only
    ring
  rw [ha, e1, hb, e2]
  ring

/-- Twelve integrations by parts: Ξ decays like t⁻¹². -/
theorem C_eq_iter (k : ℕ) (t : ℝ) (ht : t ≠ 0) :
    C t = (-(t ^ 2)⁻¹) ^ k * ∫ r in Ioi (0:ℝ), p (2 * k) r * Real.cos (t * r) := by
  induction k with
  | zero => simp only [pow_zero, one_mul, Nat.mul_zero]; rfl
  | succ k ih =>
    rw [ih, ibp_two (p (2 * k)) (p (2 * k + 1)) (p (2 * k + 1 + 1)) t ht (dp _) (dp _)
      (odd_jet (2 * k + 1) ⟨k, rfl⟩) (p_decay _) (p_decay _) (p_int _) (p_int _) (p_int _)]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, pow_succ]
    ring

theorem C_bound_large (t : ℝ) (ht : 0 < t) :
    |C t| ≤ (∫ r in Ioi (0:ℝ), |p 12 r|) / t ^ 12 := by
  rw [C_eq_iter 6 t ht.ne']
  have hI : |∫ r in Ioi (0:ℝ), p (2 * 6) r * Real.cos (t * r)| ≤
      ∫ r in Ioi (0:ℝ), |p 12 r| := by
    refine abs_integral_le_integral_abs.trans (integral_mono ?_ ?_ ?_)
    · exact (thetaSeries_cos_integrable (Q 12) t).abs
    · exact (p_int 12).abs
    · intro r
      simp only
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [abs_mul, abs_pow, abs_neg, abs_inv, abs_of_pos (by positivity : (0:ℝ) < t ^ 2)]
  calc ((t ^ 2)⁻¹) ^ 6 * |∫ r in Ioi (0:ℝ), p (2 * 6) r * Real.cos (t * r)|
      ≤ ((t ^ 2)⁻¹) ^ 6 * ∫ r in Ioi (0:ℝ), |p 12 r| :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = (∫ r in Ioi (0:ℝ), |p 12 r|) / t ^ 12 := by
        have ht0 : t ≠ 0 := ht.ne'
        first | (field_simp; ring) | field_simp | ring

/-- The normalized critical Xi profile is the normalized theta cosine transform. -/
theorem profile_eq (t : ℝ) : GenesisTidal.criticalXiProfile t = C t / C 0 := by
  unfold GenesisTidal.criticalXiProfile
  have e1 : GenesisTidal.completedXi (1 / 2 + (t : ℂ) * Complex.I) = ((4 * C t : ℝ) : ℂ) :=
    completedXi_eq_phi_cosine t
  have e0 : GenesisTidal.completedXi (1 / 2) = ((4 * C 0 : ℝ) : ℂ) := by
    have h := completedXi_eq_phi_cosine 0
    have hp : criticalPoint 0 = 1 / 2 := by simp [criticalPoint]
    rw [hp] at h
    exact h
  rw [e1, e0, ← Complex.ofReal_div, Complex.ofReal_re,
    mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]

theorem C_cont : Continuous C := by
  have h := continuous_of_dominated (μ := (volume : Measure ℝ).restrict (Ioi 0))
    (F := fun t r => phi r * Real.cos (t * r)) (bound := fun r => ‖phi r‖)
    (fun t => (thetaSeries_cos_integrable phiPoly t).aestronglyMeasurable)
    (fun t => ae_of_all _ fun r => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
    (thetaSeries_integrableOn phiPoly).norm
    (ae_of_all _ fun r => by fun_prop)
  exact h

theorem profile_cont : Continuous GenesisTidal.criticalXiProfile := by
  have h : GenesisTidal.criticalXiProfile = fun t => C t / C 0 := funext profile_eq
  rw [h]
  exact C_cont.div_const _

/-- Step 1 target: the radial Xi kernel is integrable on ℝ¹⁰. -/
theorem profile_integrable_E10 :
    Integrable (fun z : EuclideanSpace ℝ (Fin 10) => GenesisTidal.criticalXiProfile ‖z‖) := by
  rw [integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin 10))))]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, Nat.reduceSub]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · exact ((continuous_pow 9).mul profile_cont).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hpow : ∀ y : ℝ, 0 < y → y ^ (-3:ℝ) = (y ^ 3)⁻¹ := by
      intro y hy
      rw [show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg hy.le, Real.rpow_natCast]
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) one_pos).const_mul
      ((∫ r in Ioi (0:ℝ), |p 12 r|) * |C 0|⁻¹)).mono' ?_ ?_
    · exact ((continuous_pow 9).mul profile_cont).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := lt_trans one_pos hy
      rw [hpow y hy0, profile_eq, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (pow_pos hy0 9),
        div_eq_mul_inv]
      have hb := C_bound_large y hy0
      calc y ^ 9 * (|C y| * |C 0|⁻¹)
          ≤ y ^ 9 * ((∫ r in Ioi (0:ℝ), |p 12 r|) / y ^ 12 * |C 0|⁻¹) := by gcongr
        _ = (∫ r in Ioi (0:ℝ), |p 12 r|) * |C 0|⁻¹ * (y ^ 3)⁻¹ := by
            have hy1 : y ≠ 0 := hy0.ne'
            first | (field_simp; ring) | field_simp | ring

#print axioms ibp_two
#print axioms C_eq_iter
#print axioms C_bound_large
#print axioms profile_eq
#print axioms profile_cont
#print axioms profile_integrable_E10

end GenesisXiMoment

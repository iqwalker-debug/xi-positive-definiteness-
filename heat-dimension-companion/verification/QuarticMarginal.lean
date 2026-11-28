import QuarticSpectrum
import RadialWalk
open MeasureTheory Polynomial Real Filter Set
open scoped Topology
noncomputable section
namespace HeatChecks

private theorem qcont (m : ℕ) (l : ℝ) : Continuous (quarticQ m l) := by
  unfold quarticQ weight; fun_prop

private theorem qdiff (m : ℕ) (l x : ℝ) :
    HasDerivAt (quarticQ m l) (-quarticQ (m+1) l x) x := by
  have hd := (((phys m).hasDerivAt (x-l/2)).comp x ((hasDerivAt_id x).sub_const (l/2))).mul
    (weight_derivative l x)
  convert hd using 1
  simp [quarticQ,phys, weight]
  ring

private theorem qdec (m : ℕ) (l : ℝ) : Tendsto (quarticQ m l) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := quarticQ_bound m l
  apply squeeze_zero_norm' _ (by simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul C)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using h x hx

theorem quartic_plane (m : ℕ) (l s : ℝ) (hs : 0 ≤ s) :
    (∫ z : ℝ × ℝ, quarticQ (m+1) l (s+(z.1^2+z.2^2))) = π * quarticQ m l s := by
  obtain ⟨C,hC,h⟩ := quarticQ_bound (m+1) l
  have hi : IntegrableOn (fun r : ℝ => 2*r*(-quarticQ (m+1) l (s+r^2))) (Ioi 0) := by
    have hg := (integrable_mul_exp_neg_mul_sq (b := 1) (by norm_num)).integrableOn (s := Ioi 0)
    apply (hg.const_mul (2*C)).mono'
    · exact (by unfold quarticQ weight; fun_prop : Continuous _).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with r hr
      have hr0 : 0 ≤ r := le_of_lt hr
      have hh := h (s+r^2) (by positivity)
      simp only [Real.norm_eq_abs,abs_mul,abs_neg, abs_of_nonneg hr0, abs_of_pos (by norm_num : (0:ℝ)<2)]
      have he := exp_le_exp.mpr (show -(s+r^2) ≤ -r^2 by linarith)
      have hb := hh.trans (mul_le_mul_of_nonneg_left he hC)
      calc
        _ ≤ (2*r)*(C*exp (-r^2)) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by simp; ring
  have hh := radial_two_plane (quarticQ m l) (fun x => -quarticQ (m+1) l x) s
    (fun x _ => qdiff m l x) (qdec m l) hi
  simp only [neg_neg, div_eq_inv_mul, integral_const_mul] at hh
  calc
    _ = π * (π⁻¹ * ∫ z : ℝ × ℝ, quarticQ (m+1) l (s+(z.1^2+z.2^2))) := by
      rw [← mul_assoc, mul_inv_cancel₀ pi_ne_zero, one_mul]
    _ = _ := by rw [hh]

private def sqsum {d : ℕ} (v : Fin d → ℝ) := ∑ i, (v i)^2

private theorem sqsum_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ sqsum v :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (v i))

private theorem coord_int (d j : ℕ) (l s : ℝ) (hs : 0 ≤ s) :
    Integrable fun v : Fin d → ℝ => quarticQ j l (s+sqsum v) := by
  obtain ⟨C,hC,h⟩ := quarticQ_bound j l
  have hg := Integrable.fin_nat_prod (n := d) (μ := fun _ => volume)
    (f := fun _ x => exp (-x^2)) (fun _ => by simpa using integrable_exp_neg_mul_sq (b := 1) (by norm_num))
  apply (hg.const_mul C).mono'
  · apply Continuous.aestronglyMeasurable
    apply (qcont j l).comp
    unfold sqsum
    fun_prop
  · filter_upwards with v
    have hp := h (s+sqsum v) (add_nonneg hs (sqsum_nonneg _))
    have he := exp_le_exp.mpr (show -(s+sqsum v) ≤ -(sqsum v) by linarith)
    simpa [sqsum, ← Finset.sum_neg_distrib, ← Real.exp_sum] using hp.trans (mul_le_mul_of_nonneg_left he hC)

private theorem peel {d : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : (Fin (d+1) → ℝ) → B) (hi : Integrable f) :
    (∫ v, f v) = ∫ a : ℝ, ∫ w : Fin d → ℝ, f (Fin.cons a w) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm
  rw [← mp.integral_comp' f]
  rw [Measure.volume_eq_prod]
  have hh := integral_prod _ ((mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hi)
  simp only [Function.comp_apply] at hh
  rw [hh]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private theorem sqsum_cons {d : ℕ} (a : ℝ) (v : Fin d → ℝ) :
    sqsum (Fin.cons a v) = a^2+sqsum v := by simp [sqsum,Fin.sum_univ_succ]

/-- Integrating away all 2m transverse coordinates, including the
normalizing power of pi, with no marginal or integrability hypothesis. -/
theorem quartic_transverse (m j : ℕ) (l s : ℝ) (hs : 0 ≤ s) :
    (∫ v : Fin (2*m) → ℝ, quarticQ (j+m) l (s+sqsum v)) = π^m * quarticQ j l s := by
  induction m generalizing s j with
  | zero =>
    have hv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := Measure.pi_empty_univ (fun _ => volume)
    simp [sqsum, MeasureTheory.measureReal_def, hv]
  | succ m ih =>
    change (∫ v : Fin (2*m+2) → ℝ, quarticQ (j+(m+1)) l (s+sqsum v)) = _
    rw [peel _ (coord_int _ _ l s hs)]
    simp_rw [sqsum_cons, ← add_assoc s]
    have one (a : ℝ) := peel _ (coord_int (2*m+1) (j+(m+1)) l (s+a^2) (by positivity))
    simp_rw [one, sqsum_cons, ← add_assoc (s+_),
      show j+(m+1) = (j+1)+m by omega]
    have calcInner (a b : ℝ) := ih (j+1) (s+a^2+b^2) (by positivity)
    simp_rw [calcInner, integral_const_mul]
    have hi := coord_int 2 (j+1) l s hs
    have mp := (volume_preserving_finTwoArrow ℝ).symm
    have hpair := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hi
    have hint : Integrable (fun z : ℝ × ℝ => quarticQ (j+1) l (s+(z.1^2+z.2^2))) := by
      simpa [sqsum, Function.comp_def, Fin.sum_univ_two, MeasurableEquiv.finTwoArrow] using hpair
    have pair := integral_prod _ (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) hint
    have h := quartic_plane j l s hs
    rw [Measure.volume_eq_prod, pair] at h
    simp_rw [← add_assoc] at h
    rw [h, pow_succ, mul_assoc]

abbrev QuarticSpace (m : ℕ) := EuclideanSpace ℝ (Fin (2*m+1))

def quarticProfile (l Z t : ℝ) : ℂ :=
  signedTransform volume (fun r : ℝ => weight l (r^2)/Z) t

theorem quartic_axis (m : ℕ) (l Z t : ℝ) :
    signedTransform volume (fun v : QuarticSpace m => quarticQ m l (‖v‖^2)/(π^m*Z))
      (t • EuclideanSpace.single 0 1) = quarticProfile l Z t := by
  let phase (a : ℝ) := BoundedContinuousFunction.innerProbChar t a
  let T (v : Fin (2*m+1) → ℝ) := (quarticQ m l (sqsum v)/(π^m*Z)) • phase (v 0)
  have hp (a : ℝ) : ‖phase a‖ = 1 := by
    simp [phase,BoundedContinuousFunction.innerProbChar_apply,Complex.norm_exp]
  have hT : Integrable T := by
    have hi := (coord_int (2*m+1) m l 0 (by norm_num)).div_const (π^m*Z)
    apply hi.norm.mono'
    · unfold T phase
      apply Continuous.aestronglyMeasurable
      apply Continuous.smul
      · apply Continuous.div_const
        apply (qcont m l).comp
        unfold sqsum; fun_prop
      · exact (BoundedContinuousFunction.innerProbChar t).continuous.comp (continuous_apply _)
    · filter_upwards with v
      simp [T, hp]
  have move := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (2*m+1))).integral_comp' T
  have idT (v : QuarticSpace m) : T ((MeasurableEquiv.toLp 2 (Fin (2*m+1) → ℝ)).symm v) =
      (quarticQ m l (‖v‖^2)/(π^m*Z)) • BoundedContinuousFunction.innerProbChar
        (t • EuclideanSpace.single 0 1) v := by
    simp [T,sqsum,phase,EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
      BoundedContinuousFunction.innerProbChar_apply,real_inner_smul_right,
      EuclideanSpace.inner_single_right,MeasurableEquiv.toLp]
  simp_rw [idT] at move
  rw [signedTransform, move, peel T hT]
  unfold quarticProfile signedTransform
  apply integral_congr_ae
  filter_upwards with a
  simp only [T, sqsum_cons, Fin.cons_zero, integral_smul_const, integral_div]
  have hm := quartic_transverse m 0 l (a^2) (sq_nonneg a)
  simp [quarticQ,phys] at hm
  change ((∫ v : Fin (2*m) → ℝ, quarticQ m l (a^2+sqsum v))/(π^m*Z)) • phase a = _
  have hh : (∫ v : Fin (2*m) → ℝ, quarticQ m l (a^2+sqsum v)) = π^m*weight l (a^2) := by
    simpa [quarticQ] using hm
  rw [hh, mul_div_mul_left _ _ (pow_ne_zero m pi_ne_zero)]


def quarticMass (l : ℝ) := ∫ r : ℝ, weight l (r^2)

theorem quarticMass_pos (l : ℝ) : 0 < quarticMass l := by
  have hi : Integrable (fun r : ℝ => weight l (r^2)) := by
    simpa [quarticQ,phys,Real.norm_eq_abs] using quarticQ_integrable (E := ℝ) 0 l
  exact integral_pos_of_integrable_nonneg_nonzero (x := 0)
    (by unfold weight; fun_prop) hi (fun r => (exp_pos _).le) (exp_pos _).ne'

/-- Exact positive-spectral-representation endpoint for the normalized quartic
Fourier kernel on every odd Euclidean space of dimension at least three. -/
theorem normalized_quartic_representation (n : ℕ) :
    ∃ z : ℝ, (phys (n+1)).eval z = 0 ∧ (∀ y > z, 0 < (phys (n+1)).eval y) ∧
      ∀ l : ℝ, (∃ μ : Measure (QuarticSpace (n+1)), IsFiniteMeasure μ ∧
        charFun μ = fun t => quarticProfile l (quarticMass l) ‖t‖) ↔ l ≤ -2*z := by
  obtain ⟨z,hz,hp,edge⟩ := quartic_spectral_threshold (E := QuarticSpace (n+1)) n
  refine ⟨z,hz,hp,fun l => ?_⟩
  have hZ := quarticMass_pos l
  exact edge l _ (mul_pos (pow_pos pi_pos _) hZ) (EuclideanSpace.single 0 1) (by simp)
    _ (fun s _ => quartic_axis _ _ _ _)

end HeatChecks
#print axioms HeatChecks.quartic_transverse
#print axioms HeatChecks.quartic_axis
#print axioms HeatChecks.normalized_quartic_representation

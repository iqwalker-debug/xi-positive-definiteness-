import QuarticMarginal
import HermiteScale
import FourierGram

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace HeatChecks

/-- The one-dimensional transform is continuous and real, as required by
the classical real radial form of Bochner's theorem. -/
theorem quartic_profile_regular (l Z : ℝ) (hZ : 0 < Z) :
    Continuous (quarticProfile l Z) ∧ ∀ t, (quarticProfile l Z t).im = 0 := by
  let f (r : ℝ) := weight l (r^2)/Z
  have hc : Continuous f := by unfold f weight; fun_prop
  have hi : Integrable f := by
    simpa [f,quarticQ,phys,Real.norm_eq_abs] using (quarticQ_integrable (E := ℝ) 0 l).div_const Z
  have hn (r : ℝ) : 0 ≤ f r := div_nonneg (Real.exp_pos _).le hZ.le
  change Continuous (signedTransform volume f) ∧ _
  constructor
  · unfold signedTransform
    apply continuous_of_dominated (bound := f)
    · intro t
      exact (hc.smul (BoundedContinuousFunction.innerProbChar t).continuous).aestronglyMeasurable
    · intro t
      filter_upwards with r
      simp [BoundedContinuousFunction.innerProbChar_apply,Complex.norm_exp,abs_of_nonneg (hn r)]
    · exact hi
    · filter_upwards with r
      simp only [BoundedContinuousFunction.innerProbChar_apply]
      fun_prop
  · obtain ⟨μ,hμ,rep⟩ := (positive_rep_iff volume f hc hi).2 hn
    intro t
    change (signedTransform volume f t).im = 0
    apply Complex.conj_eq_iff_im.mp
    rw [← rep, ← charFun_neg, rep]
    have hr := radial_transform_eq (E := ℝ) (fun x => weight l (x^2)/Z) (v := -t) (w := t) (norm_neg t)
    simpa [f,Real.norm_eq_abs] using hr

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Parameters with a finite positive spectral measure for the normalized
quartic profile in this dimension. -/
def spectralSet (d : ℕ) : Set ℝ := {l | ∃ μ : Measure (Space d), IsFiniteMeasure μ ∧
  charFun μ = fun t => quarticProfile l (quarticMass l) ‖t‖}

theorem spectralSet_antitone : Antitone spectralSet := by
  apply antitone_nat_of_succ_le
  intro d l h
  obtain ⟨μ,hμ,rep⟩ := h
  letI := hμ
  let drop (x : Space (d+1)) : Space d := WithLp.toLp 2 (fun i => x i.succ)
  let embed (t : Space d) : Space (d+1) := WithLp.toLp 2 (Fin.cons (0:ℝ) (fun i => t i))
  have hd : Measurable drop := by
    apply (EuclideanSpace.measurableEquiv (Fin d)).symm.measurable.comp
    apply measurable_pi_lambda
    intro i
    exact (measurable_pi_apply i.succ).comp (EuclideanSpace.measurableEquiv (Fin (d+1))).measurable
  have norm_embed (t : Space d) : ‖embed t‖ = ‖t‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    simp [embed, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  have pairing (x : Space (d+1)) (t : Space d) :
      inner ℝ (drop x) t = inner ℝ x (embed t) := by
    simp [drop, embed, PiLp.inner_apply, Fin.sum_univ_succ]
  refine ⟨μ.map drop, inferInstance, funext fun t => ?_⟩
  have eqt := congrFun rep (embed t)
  rw [← norm_embed t]
  change _ = quarticProfile l (quarticMass l) ‖embed t‖
  rw [← eqt]
  rw [charFun_apply, charFun_apply, integral_map hd.aemeasurable (by fun_prop)]
  simp_rw [pairing]

theorem odd_spectralSet (n : ℕ) : spectralSet (2*n+3) = Iic (-2*Z n) := by
  obtain ⟨z,hz,hpos,h⟩ := normalized_quartic_representation n
  obtain ⟨a,hc⟩ := Zchart n
  have he : z = Z n := by
    rcases lt_trichotomy z (Z n) with hl|he|hg
    · exact False.elim ((hpos _ hl).ne' hc.root)
    · exact he
    · exact False.elim ((hc.positive _ hg).ne' hz)
  ext l
  change (l ∈ spectralSet (2*(n+1)+1)) ↔ _
  simpa [spectralSet,he] using h l

/-- Concrete Gram inequality at and below the odd threshold for arbitrary
finite point sets and arbitrary real coefficients. -/
theorem quartic_gram (n : ℕ) {l : ℝ} (hl : l ≤ -2*Z n) {ι : Type*} [Fintype ι]
    (v : ι → Space (2*n+3)) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, (c i*c j)*(quarticProfile l (quarticMass l) ‖v i-v j‖).re := by
  have member : l ∈ spectralSet (2*n+3) := by rw [odd_spectralSet]; exact hl
  obtain ⟨μ,hμ,rep⟩ := member
  letI := hμ
  have eqpair (i j : ι) : (quarticProfile l (quarticMass l) ‖v i-v j‖).re =
      ∫ w, Real.cos (inner ℝ w (v i) - inner ℝ w (v j)) ∂μ := by
    have rt := congrFun rep (v i-v j)
    change charFun μ (v i-v j) = quarticProfile l (quarticMass l) ‖v i-v j‖ at rt
    rw [← rt, charFun_eq_integral_innerProbChar]
    have h := integral_re ((BoundedContinuousFunction.innerProbChar (v i-v j)).integrable (μ := μ))
    refine h.symm.trans ?_
    apply integral_congr_ae
    filter_upwards with w
    change (Complex.exp ((inner ℝ w (v i-v j) : ℝ) * Complex.I)).re = _
    rw [Complex.exp_ofReal_mul_I_re, inner_sub_right]
  simp_rw [eqpair]
  exact cosine_spectral_gram μ (fun i w => inner ℝ w (v i)) (fun i => by fun_prop) c

/-- Actual suprema in both parities, with the real dimensions below three
irrelevant to the limit. No endpoint or asymptotic hypotheses. -/
theorem spectral_dimension_limit :
    Tendsto (fun d : ℕ => sSup (spectralSet d) / Real.sqrt (d:ℝ)) atTop (𝓝 (-2)) := by
  let E (d : ℕ) := sSup (spectralSet (max d 3))
  have nonempty' (d : ℕ) : (spectralSet d).Nonempty := by
    have h := spectralSet_antitone (show d ≤ 2*d+3 by omega)
    refine ⟨-2*Z d, h ?_⟩
    rw [odd_spectralSet]
    exact Set.mem_Iic.mpr le_rfl
  have upper (d : ℕ) (hd : 3 ≤ d) : BddAbove (spectralSet d) := by
    have h := spectralSet_antitone hd
    have b := odd_spectralSet 0
    change spectralSet 3 = _ at b
    exact (b ▸ bddAbove_Iic : BddAbove (spectralSet 3)).mono h
  have mono : Antitone E := by
    intro i j hij
    exact csSup_le_csSup (upper _ (le_max_right _ _)) (nonempty' _)
      (spectralSet_antitone (max_le_max_right _ hij))
  have odd (n : ℕ) : E (2*n+3) = -2*Z n := by
    simp [E,odd_spectralSet,csSup_Iic]
  apply (dimension_scale E mono odd).congr'
  filter_upwards [eventually_ge_atTop 3] with d hd
  simp [E,max_eq_left hd]

end HeatChecks
#print axioms HeatChecks.quartic_profile_regular
#print axioms HeatChecks.quartic_gram
#print axioms HeatChecks.odd_spectralSet
#print axioms HeatChecks.spectral_dimension_limit

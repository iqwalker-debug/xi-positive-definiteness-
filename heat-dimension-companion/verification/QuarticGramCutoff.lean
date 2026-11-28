import QuarticDimension
import Bochner.Main

open MeasureTheory
noncomputable section
namespace HeatChecks

/-- Real finite-Gram positivity for the normalized radial quartic profile. -/
def QuarticGramPSD (d : ℕ) (l : ℝ) : Prop :=
  ∀ (k : ℕ) (v : Fin k → Space d) (c : Fin k → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * (quarticProfile l (quarticMass l) ‖v i-v j‖).re

private theorem profile_zero (l : ℝ) : quarticProfile l (quarticMass l) 0 = 1 := by
  unfold quarticProfile signedTransform
  simp only [BoundedContinuousFunction.innerProbChar_zero, BoundedContinuousFunction.coe_one, Pi.one_apply,
    Complex.real_smul, mul_one, integral_complex_ofReal, integral_div]
  rw [← quarticMass, div_self (quarticMass_pos l).ne']
  norm_num

/-- On this real even kernel, the complex Gram inequality is the sum of the
two real Gram inequalities for the real and imaginary coefficient vectors. -/
theorem quarticGramPSD_spectral {d : ℕ} {l : ℝ} (hg : QuarticGramPSD d l) :
    l ∈ spectralSet d := by
  let K (v : Space d) := quarticProfile l (quarticMass l) ‖v‖
  obtain ⟨hc,hr⟩ := quartic_profile_regular l _ (quarticMass_pos l)
  have him (v : Space d) : (K v).im = 0 := hr _
  have hpd : IsPositiveDefinite K := by
    constructor
    · intro v
      change quarticProfile l (quarticMass l) ‖-v‖ = _
      rw [norm_neg]
      exact (Complex.conj_eq_iff_im.mpr (him v)).symm
    · intro k v c
      have ha := hg k v (fun i => (c i).re)
      have hb := hg k v (fun i => (c i).im)
      have pair (i j : Fin k) :
          ((starRingEnd ℂ (c i)) * c j * K (v i-v j)).re =
          (c i).re*(c j).re*(K (v i-v j)).re +
          (c i).im*(c j).im*(K (v i-v j)).re := by
        simp [Complex.mul_re, him]
        ring
      simp only [Complex.re_sum, pair, Finset.sum_add_distrib]
      exact add_nonneg ha hb
  have hz : K 0 = 1 := by simpa [K] using profile_zero l
  obtain ⟨μ,hμ,_⟩ := bochner_theorem K (hc.comp continuous_norm) hpd hz
  exact ⟨(μ : Measure (Space d)), inferInstance, funext hμ⟩

/-- For every odd dimension at least three, including the endpoint, the
normalized quartic kernel has positive semidefinite finite Gram matrices
exactly on the half-line determined by the largest Hermite zero. -/
theorem quartic_gram_iff (n : ℕ) (l : ℝ) :
    QuarticGramPSD (2*n+3) l ↔ l ≤ -2*Z n := by
  constructor
  · intro hg
    have member := quarticGramPSD_spectral hg
    rwa [odd_spectralSet] at member
  · intro hl k v c
    exact quartic_gram n hl v c

/-- A finite real negative Gram witness exists above every odd cutoff. -/
theorem quartic_negative_witness (n : ℕ) {l : ℝ} (hl : -2*Z n < l) :
    ∃ (k : ℕ) (v : Fin k → Space (2*n+3)) (c : Fin k → ℝ),
      (∑ i, ∑ j, c i*c j*(quarticProfile l (quarticMass l) ‖v i-v j‖).re) < 0 := by
  have h := mt (quartic_gram_iff n l).mp hl.not_ge
  unfold QuarticGramPSD at h
  push_neg at h
  exact h

end HeatChecks
#print axioms HeatChecks.quartic_gram_iff
#print axioms HeatChecks.quartic_negative_witness

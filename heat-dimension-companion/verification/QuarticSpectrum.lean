import HermiteRoots
import RadialSpectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.Positivity

open MeasureTheory Polynomial Real Filter
noncomputable section
namespace HeatChecks

private theorem poly_exp_bound (P : ℝ[X]) :
    ∃ C ≥ (0:ℝ), ∀ x ≥ (0:ℝ), |P.eval x| ≤ C * exp x := by
  induction P using Polynomial.induction_on' with
  | monomial n a =>
    refine ⟨|a| * n.factorial, by positivity, ?_⟩
    intro x hx
    have h := (div_le_iff₀ (show 0 < (n.factorial:ℝ) by positivity)).1 (pow_div_factorial_le_exp x hx n)
    simp only [eval_monomial, abs_mul, abs_pow, abs_of_nonneg hx]
    calc
      _ ≤ |a| *(exp x*n.factorial) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = _ := by ring
  | add P Q hP hQ =>
    obtain ⟨C,hC,h⟩ := hP
    obtain ⟨D,hD,k⟩ := hQ
    refine ⟨C+D,add_nonneg hC hD,fun x hx => ?_⟩
    rw [eval_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h x hx) (k x hx))

/-- Odd spectral numerator in squared-radius coordinates, with the Hermite
normalization of the manuscript. -/
def quarticQ (m : ℕ) (l x : ℝ) := (phys m).eval (x-l/2) * weight l x

theorem quarticQ_deriv (m : ℕ) (l x : ℝ) :
    quarticQ m l x = (-1:ℝ)^m * deriv^[m] (weight l) x := by
  rw [rodrigues, ← mul_assoc, ← mul_pow]
  simp [quarticQ]

theorem quarticQ_bound (m : ℕ) (l : ℝ) : ∃ C ≥ (0:ℝ), ∀ x ≥ (0:ℝ),
    |quarticQ m l x| ≤ C * exp (-x) := by
  let P := (phys m).comp (X-C (l/2))
  obtain ⟨B,hB,h⟩ := poly_exp_bound P
  refine ⟨B*exp ((l+2)^2/4), by positivity, fun x hx => ?_⟩
  have hp := h x hx
  simp [P,eval_comp] at hp
  rw [quarticQ, weight, abs_mul, abs_of_pos (exp_pos _)]
  calc
    _ ≤ (B*exp x)*exp (-x^2+l*x) := mul_le_mul_of_nonneg_right hp (exp_pos _).le
    _ = B*exp (x+(-x^2+l*x)) := by rw [mul_assoc, ← exp_add]
    _ ≤ B*exp ((l+2)^2/4 + -x) := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply exp_le_exp.mpr
      nlinarith [sq_nonneg (2*x-(l+2))]
    _ = _ := by rw [mul_assoc, ← exp_add]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem quarticQ_integrable (m : ℕ) (l : ℝ) :
    Integrable (fun x : E => quarticQ m l (‖x‖^2)) := by
  obtain ⟨C,hC,h⟩ := quarticQ_bound m l
  have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := 1) (by norm_num) 0 (0:E)).norm
  have hg' : Integrable (fun x : E => exp (-(‖x‖^2))) := by
    simpa [Complex.norm_exp, ← Complex.ofReal_pow] using hg
  apply (hg'.const_mul C).mono'
  · unfold quarticQ weight
    fun_prop
  · exact Eventually.of_forall fun x => h _ (sq_nonneg ‖x‖)

/-- Under the single-axis transform identity, the candidate radial kernel has
a positive spectral representation precisely up to the all-order threshold. -/
theorem quartic_spectral_threshold (n : ℕ) :
    ∃ z : ℝ, (phys (n+1)).eval z = 0 ∧ (∀ y > z, 0 < (phys (n+1)).eval y) ∧
      ∀ (l : ℝ) (D : ℝ) (_ : 0 < D) (e : E) (_ : ‖e‖ = 1) (F : ℝ → ℂ),
      (∀ s ≥ (0:ℝ), signedTransform volume (fun x : E => quarticQ (n+1) l (‖x‖^2)/D)
        (s • e) = F s) →
      ((∃ μ : Measure E, IsFiniteMeasure μ ∧ charFun μ = fun t => F ‖t‖) ↔ l ≤ -2*z) := by
  obtain ⟨z,hz,hpos,edge⟩ := quartic_endpoint_all_orders n
  refine ⟨z,hz,hpos,?_⟩
  intro l D hD e he F axis
  let p := fun r : ℝ => quarticQ (n+1) l (r^2)/D
  have hc : Continuous p := by unfold p quarticQ weight; fun_prop
  rw [radial_rep_iff e he p F hc ((quarticQ_integrable (E := E) (n+1) l).div_const D) axis, ← edge l]
  constructor
  · intro h x hx
    have hp := h (sqrt x) (sqrt_nonneg _)
    simp only [p, sq_sqrt hx, quarticQ_deriv] at hp
    exact (le_div_iff₀ hD).1 hp |> fun h => by simpa using h
  · intro h r _
    exact div_nonneg (by rw [quarticQ_deriv]; exact h _ (sq_nonneg r)) hD.le

end HeatChecks
#print axioms HeatChecks.quarticQ_integrable
#print axioms HeatChecks.quartic_spectral_threshold

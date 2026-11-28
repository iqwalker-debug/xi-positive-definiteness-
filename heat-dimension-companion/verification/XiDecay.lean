import AnalyticBridges
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Filter Set
open scoped Topology
namespace HeatChecks

def thetaX (r : ℝ) (n : ℕ) := Real.pi * ((n:ℝ)+1)^2 * Real.exp (2*r)
def thetaTerm (r : ℝ) (n : ℕ) :=
  let X := thetaX r n
  Real.exp (r/2-X)*X*(2*X-3)
def thetaPhi (r : ℝ) := ∑' n : ℕ, thetaTerm r n

private theorem term_bound (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ thetaTerm r n ∧ thetaTerm r n ≤
      (32*Real.exp (r/2-Real.exp (2*r)/2))*Real.exp (-(n:ℝ)) := by
  let X := thetaX r n
  have he : 1 ≤ Real.exp (2*r) := Real.one_le_exp (by linarith)
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hp : (2:ℝ) ≤ Real.pi := Real.two_le_pi
  have hpow : (n:ℝ)+1 ≤ ((n:ℝ)+1)^2 := by nlinarith [sq_nonneg (n:ℝ)]
  have hx : 2*((n:ℝ)+1)*Real.exp (2*r) ≤ X := by
    dsimp [X,thetaX]; gcongr
  have hx2 : 2 ≤ X := by nlinarith [mul_nonneg hn (Real.exp_pos (2*r)).le]
  have hsplit : Real.exp (2*r)/2+n ≤ X/2 := by
    nlinarith [mul_nonneg hn (sub_nonneg.mpr he)]
  have hq : X/4 ≤ Real.exp (X/4) := by linarith [Real.add_one_le_exp (X/4)]
  have hpoly : X*(2*X-3) ≤ 32*Real.exp (X/4)*Real.exp (X/4) := by
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ X/4) hq]
  change 0 ≤ Real.exp (r/2-X)*X*(2*X-3) ∧ _
  constructor
  · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) (by linarith)
  · change Real.exp (r/2-X)*X*(2*X-3) ≤ _
    calc
      _ ≤ Real.exp (r/2-X)*(32*Real.exp (X/4)*Real.exp (X/4)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
      _ = 32*Real.exp (r/2-X/2) := by
        rw [show r/2-X/2 = (r/2-X)+(X/4+X/4) by ring, Real.exp_add,Real.exp_add]; ring
      _ ≤ 32*Real.exp ((r/2-Real.exp (2*r)/2)+(-(n:ℝ))) := by
        gcongr; linarith
      _ = _ := by rw [Real.exp_add]; ring

theorem theta_supergaussian (A : ℝ) :
    Tendsto (fun r => Real.exp (A*r^2)*thetaPhi r) atTop (𝓝 0) := by
  let C := ∑' n : ℕ, Real.exp (-(n:ℝ))
  have hsum : Summable (fun n : ℕ => Real.exp (-(n:ℝ))) := Real.summable_exp_neg_nat
  have bound (r : ℝ) (hr : 0 ≤ r) :
      0 ≤ thetaPhi r ∧ thetaPhi r ≤ 32*Real.exp (r/2-Real.exp (2*r)/2)*C := by
    let c := 32*Real.exp (r/2-Real.exp (2*r)/2)
    have major := hsum.mul_left c
    have small := major.of_nonneg_of_le (fun n => (term_bound r hr n).1)
      (fun n => (term_bound r hr n).2)
    refine ⟨tsum_nonneg (fun n => (term_bound r hr n).1),?_⟩
    simpa [thetaPhi,c,C,tsum_mul_left] using small.tsum_le_tsum (fun n => (term_bound r hr n).2) major
  have growth := (Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop (2*(|A|+2))
  have upper : ∀ᶠ r in atTop, Real.exp (A*r^2)*thetaPhi r ≤ (32*C)*Real.exp (-r) := by
    filter_upwards [growth,eventually_ge_atTop (1:ℝ)] with r hg hr
    have hr0 : 0 ≤ r := by linarith
    have hcalc := (le_div_iff₀ (show 0 < r^2 by positivity)).1 hg
    have he := Real.exp_le_exp.mpr (show r ≤ 2*r by linarith)
    have he2 : A*r^2+(r/2-Real.exp (2*r)/2) ≤ -r := by
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self A) (sq_nonneg r),
        mul_nonneg hr0 (show 0 ≤ r-1 by linarith)]
    calc
      _ ≤ Real.exp (A*r^2)*(32*Real.exp (r/2-Real.exp (2*r)/2)*C) :=
        mul_le_mul_of_nonneg_left (bound r hr0).2 (Real.exp_pos _).le
      _ = (32*C)*Real.exp (A*r^2+(r/2-Real.exp (2*r)/2)) := by rw [Real.exp_add]; ring
      _ ≤ _ := by
        have hc : 0 ≤ C := tsum_nonneg (fun n => (Real.exp_pos _).le)
        gcongr
  have lower : ∀ᶠ r in atTop, 0 ≤ Real.exp (A*r^2)*thetaPhi r := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact mul_nonneg (Real.exp_pos _).le (bound r hr).1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (32*C)) lower upper

/-- For the concrete tilted theta profile, even only on the positive ray,
a finite nonzero positive Laplace representation is impossible. -/
theorem xi_no_laplace (l : ℝ) (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsFiniteMeasure μ] (hne : μ ≠ 0)
    (hi : ∀ x ≥ (0:ℝ), MeasureTheory.Integrable (fun t : ℝ => Real.exp (-t*x)) μ)
    (rep : ∀ r ≥ (0:ℝ), Real.exp (l*r^2)*thetaPhi r =
      ∫ t : ℝ, Real.exp (-t*r^2) ∂μ) : False := by
  obtain ⟨n,c,hc,lower⟩ := laplace_lower μ hne hi
  obtain ⟨r,hr,small⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((theta_supergaussian ((n:ℝ)+l)).eventually_lt_const hc)).exists
  have hb := lower (r^2) (sq_nonneg r)
  rw [← rep r hr, ← mul_assoc, ← Real.exp_add, ← add_mul] at hb
  exact (not_lt_of_ge hb) small

end HeatChecks
#print axioms HeatChecks.theta_supergaussian

#print axioms HeatChecks.xi_no_laplace

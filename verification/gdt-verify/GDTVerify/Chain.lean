import Mathlib
import GDTVerify.Horizon
import GDTVerify.BinarySearch

/-!
# Full-label recovery skeleton (EJS Theorem E proof, deterministic part)

Source: EJS radial-LP section, l. 143: "let z be the smallest nonnegative integer with
64z² ≥ 3·2^{j_δ}, and put M = 3 + z ... every finite label lies strictly below
3 + sqrt(3/δ) ≤ M ... Run Corollary D at this cap, returning the capped value if it is below M
and ∞ if it equals M. On the single concentration event all decisions are correct."

Formalized (assuming every decision is correct, i.e. on the concentration event, and the
analytic comparator step `δ ≤ x_{D-3}`): the procedure returns the finite label `D` exactly,
returns the cap `M` (reported as ∞) for infinite capacity, and uses at most `⌈log₂ M⌉`
decisions, with `M < 4 + sqrt(6/δ)`.
-/

namespace GDT.Chain

open GDT.Horizon GDT.BinarySearch

/-- Finite capacity `D ≥ 1`: bisection over `1..M` with correct decisions `d ≤ min(D, M)`
returns `D` (strictly below the cap, so it is reported as finite) in `≤ ⌈log₂ M⌉` steps. -/
theorem recover_finite (j z D : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (he1 : δ / 128 < (2:ℝ)⁻¹ ^ j) (he2 : (2:ℝ)⁻¹ ^ j ≤ δ / 64)
    (hz : 3 * 2 ^ j ≤ 64 * z ^ 2) (hzmin : ∀ y : ℕ, 3 * 2 ^ j ≤ 64 * y ^ 2 → z ≤ y)
    (hD1 : 1 ≤ D) (hcomp : 4 ≤ D → δ ≤ xm ((D : ℝ) - 3))
    (p : ℕ → Bool) (hp : ∀ d, p d = true ↔ d ≤ D) :
    D < 3 + z ∧ (bisect p 1 (3 + z)).1 = D ∧ (bisect p 1 (3 + z)).2 ≤ Nat.clog 2 (3 + z) ∧
      ((3 + z : ℕ) : ℝ) < 4 + Real.sqrt (6 / δ) := by
  have hH := ejs_horizon D δ hδ hcomp
  obtain ⟨hM1, hM2⟩ := ejs_stopping_rule j z δ hδ he1 he2 hz hzmin
  have hlt : (D : ℝ) < ((3 + z : ℕ) : ℝ) := lt_of_lt_of_le hH hM1
  have hltN : D < 3 + z := by exact_mod_cast hlt
  obtain ⟨h1, h2⟩ := identify_capped (3 + z) D hD1 hltN.le p hp
  exact ⟨hltN, h1, h2, hM2⟩

/-- Infinite capacity: every decision "D ≥ d" is yes, so bisection returns the cap `M`
(reported as ∞) in `≤ ⌈log₂ M⌉` steps. -/
theorem recover_infinite (z : ℕ) (p : ℕ → Bool) (hp : ∀ d, p d = true ↔ d ≤ 3 + z) :
    (bisect p 1 (3 + z)).1 = 3 + z ∧ (bisect p 1 (3 + z)).2 ≤ Nat.clog 2 (3 + z) :=
  identify_capped (3 + z) (3 + z) (by omega) le_rfl p hp

end GDT.Chain

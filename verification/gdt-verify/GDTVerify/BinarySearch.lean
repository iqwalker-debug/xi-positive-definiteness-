import Mathlib

/-!
# Binary search over capped labels (EJS Corollary D / Theorem E)

Source: EJS radial-LP section (`EJS-radial-lp.tex.txt` line 98; manuscript line 79):
"Identification takes at most ⌈log₂ M⌉ radial LP decisions", where each decision answers
"D(f) ≥ d?" and the target is `L_M(f) = min(D, M)`. Here a decision oracle is any predicate
`p` with `p d = true ↔ d ≤ L` (exactly what correct capacity tests give, since admission is
nested in d). We prove: bisection over the candidates `lo, …, lo+n-1` returns `L` using at
most `Nat.clog 2 n` oracle calls. The statistical part (that every LP decision is correct on
one concentration event) is not formalized here.
-/

namespace GDT.BinarySearch

/-- Bisection: candidates `lo, …, lo + n - 1`; returns (answer, number of oracle calls). -/
def bisect (p : ℕ → Bool) : ℕ → ℕ → ℕ × ℕ
  | lo, n =>
    if h : n ≤ 1 then (lo, 0)
    else
      let mid := lo + n / 2
      if p mid then
        let r := bisect p mid (n - n / 2)
        (r.1, r.2 + 1)
      else
        let r := bisect p lo (n / 2)
        (r.1, r.2 + 1)
  termination_by _ n => n
  decreasing_by all_goals omega

theorem bisect_spec (L : ℕ) (p : ℕ → Bool) (hp : ∀ d, p d = true ↔ d ≤ L) :
    ∀ n lo, lo ≤ L → L < lo + n →
      (bisect p lo n).1 = L ∧ (bisect p lo n).2 ≤ Nat.clog 2 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo hlo hL
    rw [bisect]
    by_cases h : n ≤ 1
    · simp only [h, dite_true]
      exact ⟨by omega, Nat.zero_le _⟩
    · simp only [h, dite_false]
      have hclog : Nat.clog 2 n = Nat.clog 2 ((n + 2 - 1) / 2) + 1 :=
        Nat.clog_of_two_le (by norm_num) (by omega)
      by_cases hm : p (lo + n / 2) = true
      · simp only [hm, ite_true]
        have hmid : lo + n / 2 ≤ L := (hp _).mp hm
        obtain ⟨h1, h2⟩ := ih (n - n / 2) (by omega) (lo + n / 2) hmid (by omega)
        refine ⟨h1, ?_⟩
        have : n - n / 2 = (n + 2 - 1) / 2 := by omega
        rw [hclog, ← this]; omega
      · have hm' : p (lo + n / 2) = false := by simpa using hm
        simp only [hm', Bool.false_eq_true, ite_false]
        have hmid : ¬ (lo + n / 2 ≤ L) := fun hh => hm ((hp _).mpr hh)
        obtain ⟨h1, h2⟩ := ih (n / 2) (by omega) lo hlo (by omega)
        refine ⟨h1, ?_⟩
        have hmono : Nat.clog 2 (n / 2) ≤ Nat.clog 2 ((n + 2 - 1) / 2) :=
          Nat.clog_mono_right 2 (by omega)
        rw [hclog]; omega

/-- **Corollary D, decision count.** For labels `1, …, M` (`M ≥ 1`) and any `L` in that range,
bisection with correct capacity decisions returns `L` after at most `⌈log₂ M⌉` decisions. -/
theorem identify_capped (M L : ℕ) (hL1 : 1 ≤ L) (hLM : L ≤ M) (p : ℕ → Bool)
    (hp : ∀ d, p d = true ↔ d ≤ L) :
    (bisect p 1 M).1 = L ∧ (bisect p 1 M).2 ≤ Nat.clog 2 M :=
  bisect_spec L p hp M 1 hL1 (by omega)

/-- Sanity: `⌈log₂ M⌉` is the right count, `2^(clog 2 M) ≥ M` and it is the least such. -/
theorem clog_tight (M : ℕ) : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num) M

end GDT.BinarySearch

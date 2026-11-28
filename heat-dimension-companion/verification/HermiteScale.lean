import HermiteRoots

noncomputable section
open Polynomial Set Filter
open scoped Topology Polynomial
namespace HeatChecks

/-- Z n is the largest root of order n+1. -/
def Z (n : ℕ) : ℝ := ((allLastSigns n).choose_spec).choose

theorem Zchart (n : ℕ) : ∃ a, LastSigns (n+1) a (Z n) :=
  ⟨_, ((allLastSigns n).choose_spec).choose_spec⟩

theorem chart_unique {n : ℕ} {a b z w : ℝ} (h : LastSigns n a z) (k : LastSigns n b w) :
    z = w := by
  rcases lt_trichotomy z w with hl|he|hg
  · exact False.elim ((h.positive w hl).ne' k.root)
  · exact he
  · exact False.elim ((k.positive z hg).ne' h.root)

theorem Zmono : StrictMono Z := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨a,h⟩ := Zchart n
  obtain ⟨w,k⟩ := nextLastSigns h
  obtain ⟨b,j⟩ := Zchart (n+1)
  exact (chart_unique k j) ▸ k.lt_root

theorem Zzero : Z 0 = 0 := by
  obtain ⟨a,h⟩ := Zchart 0
  have hh := h.root
  simpa [phys] using hh

theorem eval_step (j : ℕ) (x : ℝ) :
    (phys (j+2)).eval x = 2*x*(phys (j+1)).eval x - 2*(j+1:ℝ)*(phys j).eval x := by
  conv_lhs => rw [phys, phys_derivative]
  simp

theorem eval_dominates (j : ℕ) (x : ℝ) (hx : 0 < x) (hb : 2*(j:ℝ) ≤ x^2) :
    0 < (phys j).eval x ∧ x*(phys j).eval x ≤ (phys (j+1)).eval x := by
  induction j with
  | zero => simp [phys]; linarith
  | succ n ih =>
    obtain ⟨hp,hq⟩ := ih (by push_cast at hb; linarith)
    have hpos := lt_of_lt_of_le (mul_pos hx hp) hq
    refine ⟨hpos,?_⟩
    rw [eval_step]
    push_cast at hb
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) hp.le,
      mul_nonneg hx.le (sub_nonneg.mpr hq)]

theorem Zupper (n : ℕ) : Z n ≤ Real.sqrt (2*(n+1:ℝ)) := by
  by_contra! h
  have hx := (Real.sqrt_nonneg _).trans_lt h
  have hb : 2*(n:ℝ) ≤ (Z n)^2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 2*(n+1:ℝ) by positivity),
      mul_self_lt_mul_self (Real.sqrt_nonneg _) h]
  obtain ⟨hp,hq⟩ := eval_dominates n (Z n) hx hb
  obtain ⟨_,hc⟩ := Zchart n
  rw [hc.root] at hq
  exact (mul_pos hx hp).not_ge hq

private def ratio (n j : ℕ) : ℝ := (phys (j+1)).eval (Z n) / (phys j).eval (Z n)

private theorem prior_pos (n j : ℕ) (hj : j ≤ n) : 0 < (phys j).eval (Z n) := by
  cases j with
  | zero => simp [phys]
  | succ i =>
    obtain ⟨a, h⟩ := Zchart i
    exact h.positive _ (Zmono (by omega))

private theorem ratio_pos (n j : ℕ) (hj : j<n) : 0 < ratio n j :=
  div_pos (prior_pos _ _ (by omega)) (prior_pos _ _ (by omega))

private theorem ratio_next (n j : ℕ) (hj : j<n) :
    ratio n (j+1) = 2*Z n - 2*(j+1:ℝ)/ratio n j := by
  have hp := prior_pos n j hj.le
  have hq := prior_pos n (j+1) hj
  simp only [ratio, eval_step]
  field_simp

private theorem ratio_le (n j : ℕ) (hj : j≤n) : ratio n j ≤ 2*Z n := by
  cases j with
  | zero => simp [ratio,phys]
  | succ i =>
    rw [ratio_next n i (by omega)]
    exact sub_le_self _ (div_nonneg (by positivity) (ratio_pos n i (by omega)).le)

private theorem ratio_drop (n k j : ℕ) (hk : k ≤ j+1) (hj : j<n) :
    ratio n (j+1) ≤ ratio n j + 2*(Z n - Real.sqrt (2*(k:ℝ))) := by
  have pos := ratio_pos n j hj
  have hkj : (k:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast hk
  have ha := Real.sq_sqrt (show 0≤2*(k:ℝ) by positivity)
  rw [ratio_next n j hj]
  have h : (2*Real.sqrt (2*(k:ℝ)) - ratio n j) ≤ 2*(j+1:ℝ)/ratio n j := by
    apply (le_div_iff₀ pos).2
    nlinarith [sq_nonneg (ratio n j-Real.sqrt (2*(k:ℝ)))]
  linarith

theorem Zlower (k L : ℕ) :
    (L:ℝ)*Real.sqrt (2*(k:ℝ)) ≤ ((L:ℝ)+1)*Z (k+L) := by
  let n := k+L
  have bound (i : ℕ) (hi : i≤L) :
      ratio n (k+i) ≤ 2*Z n + (i:ℝ)*(2*(Z n-Real.sqrt (2*(k:ℝ)))) := by
    induction i with
    | zero => simpa using ratio_le n k (by dsimp [n]; omega)
    | succ i ih =>
      have step := ratio_drop n k (k+i) (by omega) (by dsimp [n]; omega)
      have pre := ih (by omega)
      rw [← Nat.add_assoc]
      push_cast
      linarith
  have h := bound L le_rfl
  obtain ⟨_,hc⟩ := Zchart n
  have hr : ratio n (k+L) = 0 := by change (phys (n+1)).eval (Z n) / _ = 0; rw [hc.root,zero_div]
  rw [hr] at h
  dsimp [n] at h
  linarith

/-- The largest-root asymptotic (order n+1) from the finite bounds above.
No Hermite asymptotic or spectral theorem is assumed. -/
theorem Zscale : Tendsto (fun n : ℕ => Z n / Real.sqrt (2*((n:ℝ)+1))) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    let b := (max a 0 + 1)/2
    have hb0 : 0 < b := by dsimp [b]; linarith [le_max_right a 0]
    have hab : a < b := by
      dsimp [b]; linarith [le_max_left a 0, max_lt ha (by norm_num : (0:ℝ)<1)]
    have hb1 : b < 1 := by dsimp [b]; linarith [max_lt ha (by norm_num : (0:ℝ)<1)]
    obtain ⟨L,hL⟩ := exists_nat_gt (a/(b-a))
    have hcoef : a*((L:ℝ)+1) < b*L := by
      have := (div_lt_iff₀ (sub_pos.mpr hab)).1 hL
      linarith
    have hden : 0 < 1-b^2 := by nlinarith [mul_pos (sub_pos.mpr hb1) (show 0<1+b by linarith)]
    obtain ⟨K,hK⟩ := exists_nat_gt (b^2*((L:ℝ)+1)/(1-b^2))
    apply eventually_atTop.2
    refine ⟨K+L, ?_⟩
    intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n = k+L := ⟨n-L, by omega⟩
    have hKk : (K:ℝ) ≤ k := by exact_mod_cast (show K ≤ k by omega)
    have hcalc := (div_lt_iff₀ hden).1 (hK.trans_le hKk)
    let D := Real.sqrt (2*((k:ℝ)+L+1))
    have hD : 0 < D := by dsimp [D]; positivity
    have hs : b*D ≤ Real.sqrt (2*(k:ℝ)) := by
      apply Real.le_sqrt_of_sq_le
      have hd2 : D^2 = 2*((k:ℝ)+L+1) := Real.sq_sqrt (by positivity)
      rw [mul_pow, hd2]
      linarith
    have hlow := Zlower k L
    have hmain := (mul_lt_mul_of_pos_right hcoef hD).trans_le
      (show b*(L:ℝ)*D ≤ (L:ℝ)*Real.sqrt (2*(k:ℝ)) by
        nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg L : 0 ≤ (L:ℝ))])
    have hscaled : a*D < Z (k+L) := by
      apply (mul_lt_mul_iff_right₀ (show 0 < (L:ℝ)+1 by positivity)).1
      linarith
    push_cast
    exact (lt_div_iff₀ hD).2 hscaled
  · intro b hb
    apply Eventually.of_forall
    intro n
    have hd : 0 < Real.sqrt (2*((n:ℝ)+1)) := by positivity
    exact (div_le_one_of_le₀ (Zupper n) hd.le).trans_lt hb

private theorem scaled_Z (A B : ℕ) (hB : 0 < B) :
    Tendsto (fun n : ℕ => (-2*Z (n+A)) / Real.sqrt (2*(n:ℝ)+B)) atTop (𝓝 (-2)) := by
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)+(B:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hlim := (tendsto_const_nhds (x := (1:ℝ))).add (ht.const_div_atTop (2*((A:ℝ)+1)-B))
  have hrs : Tendsto (fun n : ℕ =>
      Real.sqrt (2*(((n+A:ℕ):ℝ)+1)) / Real.sqrt (2*(n:ℝ)+B)) atTop (𝓝 1) := by
    have h' := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
    simp only [add_zero,Real.sqrt_one] at h'
    refine h'.congr fun n => ?_
    change Real.sqrt (1+(2*((A:ℝ)+1)-B)/(2*(n:ℝ)+B)) = _
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  have main := ((Zscale.comp (tendsto_add_atTop_nat A)).const_mul (-2:ℝ)).mul hrs
  simp only [mul_one] at main
  refine main.congr fun n => ?_
  dsimp [Function.comp_def]
  have hp : 0 < Real.sqrt (2*((n:ℝ)+A+1)) := by positivity
  push_cast
  field_simp

/-- Final squeeze for every dimension, given the established endpoint ordering
and the odd-dimensional identification. No asymptotic is an input. -/
theorem dimension_scale (E : ℕ → ℝ) (ord : Antitone E)
    (odd : ∀ n : ℕ, E (2*n+3) = -2*Z n) :
    Tendsto (fun d : ℕ => E d / Real.sqrt (d:ℝ)) atTop (𝓝 (-2)) := by
  have oddlim : Tendsto (fun n : ℕ => E (2*n+3) / Real.sqrt ((2*n+3:ℕ):ℝ)) atTop (𝓝 (-2)) := by
    simpa [odd] using scaled_Z 0 3 (by decide)
  have evenlim : Tendsto (fun n : ℕ => E (2*n+4) / Real.sqrt ((2*n+4:ℕ):ℝ)) atTop (𝓝 (-2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (scaled_Z 1 4 (by decide)) (scaled_Z 0 4 (by decide))
    · intro n
      push_cast
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      rw [← odd]
      exact ord (by omega)
    · intro n
      push_cast
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      simp only [Nat.add_zero, ← odd]
      exact ord (by omega)
  intro S hS
  obtain ⟨i,hi⟩ := eventually_atTop.1 (oddlim hS)
  obtain ⟨j,hj⟩ := eventually_atTop.1 (evenlim hS)
  apply eventually_atTop.2
  refine ⟨2*(max i j)+4,?_⟩
  intro d hd
  let k := (d-3)/2
  have hi' := le_max_left i j
  have hj' := le_max_right i j
  have hk : d=2*k+3 ∨ d=2*k+4 := by dsimp [k]; omega
  rcases hk with h|h
  · convert hi k (by dsimp [k]; omega) using 1
    simp [← h]
  · convert hj k (by dsimp [k]; omega) using 1
    simp [← h]

end HeatChecks
#print axioms HeatChecks.Zscale

#print axioms HeatChecks.dimension_scale

/-
XiVerify.PaperII — referee item 3 for Paper II (referee report 25 Nov 2026):
"Table 1 D19 must read −10.97357707941, not …942 (root −10.97357707941492944932…)".
Arithmetic only: the referee's 20-digit value rounds to …941 at 11 decimals, not …942.
The root value itself comes from external Arb enclosures and is NOT re-derived here.
Written 7 Dec 2026 (CT). No sorry.
-/
import Mathlib

namespace XiVerify.PaperII

theorem d19_rounding :
    let r : ℚ := -10.97357707941492944932
    |r - (-10.97357707941)| < 0.000000000005 ∧ ¬ (|r - (-10.97357707942)| < 0.000000000005) := by
  norm_num [abs_of_neg, abs_of_pos]

end XiVerify.PaperII

#print axioms XiVerify.PaperII.d19_rounding

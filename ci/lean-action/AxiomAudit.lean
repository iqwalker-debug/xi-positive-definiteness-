import PaperIX
import AxiomAudit.Check

/-!
CI axiom audit for the published Theorem 5.1 proof.

Building this file fails if any declaration in the `PaperIX` module depends on an
axiom outside `propext`, `Classical.choice`, `Quot.sound` (so `sorryAx`,
`Lean.ofReduceBool` from `native_decide`, or a home-made `axiom` all fail CI).
-/

#print axioms PaperIX.Theorem51.theorem_5_1

#audit_module_axioms PaperIX

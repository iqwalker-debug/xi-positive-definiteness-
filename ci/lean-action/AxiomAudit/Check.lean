import Lean
open Lean Elab Command

/-- The only axioms CI accepts. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `#audit_module_axioms M` checks every declaration defined in module `M`
and throws an error (failing the build) if any one depends on an axiom outside
`allowedAxioms`. It logs how many declarations were checked. -/
elab "#audit_module_axioms " mod:ident : command => do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? mod.getId
    | throwError "module {mod.getId} is not imported"
  let mut nChecked : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (n, _) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n != some modIdx then continue
    if n.isInternal then continue
    nChecked := nChecked + 1
    let axs ← liftCoreM (Lean.collectAxioms n)
    for a in axs do
      unless allowedAxioms.contains a do
        bad := bad.push (n, a)
  if bad.isEmpty then
    logInfo m!"axiom audit OK: {nChecked} declarations in {mod.getId} use only propext, Classical.choice, Quot.sound"
  else
    throwError "axiom audit FAILED: {bad.size} bad dependencies, e.g. {bad.toList.take 20}"

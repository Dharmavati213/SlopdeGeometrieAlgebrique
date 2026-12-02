import SGA
import Lean.Util.CollectAxioms

/-!
Audit every declaration defined in an `SGA.SGA3.*` module or living in the `SGA.SGA3`
namespace, including private declarations of those modules. Run with
`lake env lean CheckSGA3Axioms.lean` from `lean/`. The foundation files SGA 3 uses
(`SGA.Foundations.GroupScheme.*` and others) are audited by `CheckSGA1Axioms.lean`.
Only Lean's standard logical axioms are permitted; in particular this rejects
`sorryAx`, additional mathematical axioms, and native evaluation axioms.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let inSGA3Module (name : Name) : Bool :=
    match env.getModuleIdxFor? name with
    | some idx => (`SGA.SGA3).isPrefixOf env.header.moduleNames[idx.toNat]!
    | none => false
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if (`SGA.SGA3).isPrefixOf name || inSGA3Module name then
      count := count + 1
      let axioms ← collectAxioms name
      let extra := axioms.filter fun axiomName ↦ !allowed.contains axiomName
      unless extra.isEmpty do
        throwError "{name} depends on unapproved axioms: {extra}"
  unless count > 0 do
    throwError "No SGA3 declarations were imported."
  logInfo m!"Audited {count} SGA3 declarations: only propext, Classical.choice, and Quot.sound."

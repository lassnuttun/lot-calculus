import Lot
import Lot.Examples

/-! Checks that every declaration of the development depends only on the expected axioms. -/

namespace Lot.AxiomCheck

open Lean Elab Command

/-- The axioms the development may depend on: the three standard axioms of Lean. -/
def allowedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- Fails if a declaration of a module under `Lot` depends on an axiom outside
`allowedAxioms`, such as `sorryAx` from `sorry` or the axiom that `native_decide` adds. -/
elab "#check_axioms" : command => do
  let env ← getEnv
  let mut count : Nat := 0
  let mut used : NameSet := {}
  let mut bad : Array MessageData := #[]
  for h : i in [0:env.header.moduleNames.size] do
    unless (`Lot).isPrefixOf env.header.moduleNames[i] do continue
    for c in env.header.moduleData[i]!.constNames do
      count := count + 1
      for ax in ← collectAxioms c do
        used := used.insert ax
        unless allowedAxioms.contains ax do
          bad := bad.push m!"{c} depends on {ax}"
  unless bad.isEmpty do
    throwError m!"unexpected axioms:\n{MessageData.joinSep bad.toList "\n"}"
  logInfo m!"{count} declarations depend only on {used.toList}"

#check_axioms

end Lot.AxiomCheck

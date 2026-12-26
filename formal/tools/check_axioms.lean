/- Run after lake build with lake env lean tools/check_axioms.lean.
   Select by defining module so private proofs and generated declarations
   are included even when their names do not start with GlTF. -/
import GlTF
import Lean.Util.CollectAxioms

open Lean

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless (`GlTF).isPrefixOf name do continue
    modules := modules + 1
    for decl in data.constants do
      if decl.isAxiom then
        throwError m!"Unexpected axiom {decl.name} in {name}"
      unless decl.isTheorem do continue
      count := count + 1
      for ax in ← collectAxioms decl.name do
        unless allowed.contains ax do
          throwError m!"{decl.name} in {name} depends on {ax}"
  if count == 0 then throwError m!"No GlTF theorems found"
  logInfo m!"Checked {count} theorems across {modules} GlTF modules"

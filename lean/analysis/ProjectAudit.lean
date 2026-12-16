import Lean

/-! Check all imported project declarations in this build, including the
shared finite lemmas as elaborated with the Mathlib toolchain. -/

open Lean Elab Command in
elab "#auditProject" : command => do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut shared : Nat := 0
  let mut analytic : Nat := 0
  for modName in env.header.moduleNames do
    let math := (`ShellAnalysis).isPrefixOf modName
    unless math || (`Shell).isPrefixOf modName do continue
    let some idx := env.getModuleIdx? modName | throwError "missing module {modName}"
    for name in env.header.moduleData[idx.toNat]!.constNames do
      let some info := env.find? name | throwError "missing declaration {name}"
      if info.isAxiom then throwError "project axiom {name}"
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "unexpected dependency {dep} in {name}"
      if math then analytic := analytic + 1 else shared := shared + 1
  if shared == 0 || analytic == 0 then throwError "project module missing"
  logInfo m!"Checked {analytic} analysis and {shared} shared declarations. Only standard Lean axioms."

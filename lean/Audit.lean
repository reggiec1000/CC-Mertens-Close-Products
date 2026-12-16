import Shell
import Lean

/-! Fail on extra axiom dependencies, including incomplete proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for modName in env.header.moduleNames do
    unless (`Shell).isPrefixOf modName do continue
    let some idx := env.getModuleIdx? modName | throwError "missing module {modName}"
    for name in env.header.moduleData[idx.toNat]!.constNames do
      let some info := env.find? name | throwError "missing declaration {name}"
      if info.isAxiom then throwError "axiom declared in project: {name}"
      let deps ← collectAxioms name
      for dep in deps do
        unless allowed.contains dep do
          throwError "unexpected dependency {dep} in {name}"
      checked := checked + 1
  if checked == 0 then throwError "no Shell declarations found"
  logInfo m!"Checked {checked} declarations (including generated ones). Only standard Lean axioms."

#print axioms Shell.Examples.verified_count
#print axioms Shell.Ordered.ordered_count
#print axioms Shell.Moment.fixed_modulus
#print axioms Shell.Aggregate.total_sum
#print axioms Shell.Power.expand
#print axioms Shell.Orthogonality.Family.orth
#print axioms Shell.Coefficients.norm_le
#print axioms Shell.Rankin.above_sum_le
#print axioms Shell.FixedModulus.one_class
#print axioms Shell.Sizes.of_endpoints
#print axioms Shell.Sizes.weighted
#print axioms Shell.Exponents.v03
#print axioms Shell.Margins.last_range
#print axioms Shell.Margins.top_band
#print axioms Shell.Bins.moment_le

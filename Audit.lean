import Lean
import Examples

open Lean

-- Inspect every theorem and axiom in every project library module, including
-- generated lemmas. The executable and the empirical tests are separate.
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for mod in #[`Thresholds, `Recounts, `Review, `Florida, `Examples] do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    for c in env.header.moduleData[idx.toNat]!.constants do
      if c.isTheorem || c.isAxiom then
        let deps ← collectAxioms c.name
        for ax in deps do
          unless allowed.contains ax do
            throwError "{c.name} depends on forbidden axiom {ax}"
        checked := checked + 1
  if checked == 0 then throwError "No theorems found"
  logInfo m!"Checked axiom dependencies of {checked} declarations."

#print axioms Florida.integer_cutoff
#print axioms Florida.exact_boundary_iff
#print axioms Florida.aggregate_order
#print axioms Florida.manual_required_iff
#print axioms Florida.target_changes_duty_iff
#print axioms Florida.accounting
#print axioms Florida.successful_review
#print axioms Florida.agriculture_statewide_manual

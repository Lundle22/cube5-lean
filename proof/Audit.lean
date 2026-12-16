import Cube5
import Lean

open Lean

example : ∀ p : Cube5.Cell, Cube5.DrawAt p := Cube5.Solved.draw
example : Cube5.Safe Cube5.Vacant Cube5.Vacant := Cube5.Solved.strategy
example : Cube5.lines.length = 109 ∧ (∀ p : Cube5.Cell, Cube5.DrawAt p) ∧
    ∃ rule : Cube5.PlayToDraw.Rule, Cube5.PlayToDraw.Nonlosing rule ∧
      ∀ p, Cube5.PlayToDraw.Complete rule p := Cube5.Solved.result

#check Cube5.Lattice.coordinates
#check Cube5.Solved.geometry
#check Cube5.Solved.center
#check Cube5.Solved.outside
#check Cube5.Solved.strategy
#check Cube5.Solved.draw
#check Cube5.Solved.no_forced_win
#check Cube5.Solved.play
#check Cube5.Solved.result

set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut state : Lean.CollectAxioms.State := {}
  for name in #[``Cube5.Solved.draw, ``Cube5.Solved.result] do
    let (_, updated) := ((Lean.CollectAxioms.collect name).run env).run state
    state := updated
    logInfo m!"{name} uses {state.axioms}"
  for (name, info) in env.constants.toList do
    if !(`Cube5).isPrefixOf name then continue
    if info.isAxiom then throwError "Project axiom {name}"
    if !info.isTheorem then continue
    count := count + 1
    let (_, updated) := ((Lean.CollectAxioms.collect name).run env).run state
    state := updated
  for ax in state.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in Cube5"
  if count = 0 then throwError "No Cube5 theorems found"
  logInfo m!"Checked {count} Cube5 theorem declarations. Only standard axioms found."


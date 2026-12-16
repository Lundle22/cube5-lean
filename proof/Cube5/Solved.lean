import Cube5.QuietComplete
import Cube5.NormalSeatsAll
import Cube5.CenterOnly
import Cube5.MainForcedChecked
import Cube5.PlayToDraw
import Cube5.Lattice

namespace Cube5.Solved

/-- The winning rule matches five consecutive points in any integer direction. -/
theorem geometry :
    lines.Nodup ∧ lines.length = 109 ∧ ∀ a : Marks, Win a ↔ Lattice.Straight a :=
  ⟨lines_nodup,lines_length,Lattice.exact_lines⟩

/-- For X at the center, O can prevent a win by starting at a corner. -/
theorem center : Safe (One 62) (One 0) :=
  CenterOnly.center (MainForced.quiet QuietPlans.solved) NormalSeats.seats

/-- For every other opening, O can prevent a win by taking the center. -/
theorem outside : ∀ p : Cell, p ≠ 62 → Safe (One p) (One 62) :=
  OutsideVerified.defense

theorem strategy : Safe Vacant Vacant := safe_of_branches center outside

/-- After every possible first move, neither player can force a win. -/
theorem draw : ∀ p : Cell, DrawAt p := every_opening_draws strategy

theorem no_forced_win (p : Cell) :
    ¬ FirstCanForceAfter p ∧ ¬ SecondCanForceAfter p := draw p

/-- A single rule can keep either player from losing after any opening.
    If both players follow it, the game fills the board with neither side winning. -/
theorem play :
    ∃ rule : PlayToDraw.Rule, PlayToDraw.Nonlosing rule ∧ ∀ p, PlayToDraw.Complete rule p :=
  PlayToDraw.outcome strategy

theorem result :
    lines.length = 109 ∧ (∀ p : Cell, DrawAt p) ∧
    ∃ rule : PlayToDraw.Rule, PlayToDraw.Nonlosing rule ∧ ∀ p, PlayToDraw.Complete rule p :=
  ⟨lines_length,draw,play⟩

end Cube5.Solved

#check Cube5.Solved.result

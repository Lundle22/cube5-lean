import Cube5.Progress
import Cube5.SharpBook
import Cube5.SPush

namespace Cube5.Advance
open CenterTriangle

/-- The exceptional opening now needs only the 75 four-mark positions.
    Every late block in that opening has an unconditional defense. -/
theorem draw (main : Orbit.Reduced thin goal)
    (normal : NormalPlan) (first : Sharp.Anchor) (one : SPush.Pending) :
    ∀ p, DrawAt p :=
  draw_of_branches (Sharp.centerOnly (full main) normal first)
    (Progress.noncenter (SPush.single one))

end Cube5.Advance

#print axioms Cube5.Advance.draw

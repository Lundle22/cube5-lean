import Cube5.Advance
import Cube5.SharpForced
import Cube5.CenterPushNormal
import Cube5.EAttackRest
import Cube5.QuadNetwork
import Cube5.SPushNext

namespace Cube5.Checkpoint
open CenterTriangle

theorem anchors (quiet : QuadMask.Pending) : Sharp.Anchor :=
  Sharp.Seat.remaining (EAttack.reduce (QuadMask.remaining quiet))

theorem center (main : Orbit.Reduced thin goal)
    (normal : CenterPushN.Jobs) (quiet : QuadMask.Pending) : CenterDefense :=
  CenterPushN.center (full main) normal (anchors quiet) Sharp.lateChecked

/-- A conditional reduction for all 125 opening moves. -/
theorem draw (main : Orbit.Reduced thin goal)
    (normal : CenterPushN.Jobs) (quiet : QuadMask.Pending) (one : SPushNext.Pending) :
    ∀ p, DrawAt p :=
  draw_of_branches (center main normal quiet)
    (Progress.noncenter (SPushNext.single one))

end Cube5.Checkpoint

#print axioms Cube5.Checkpoint.draw
#check Cube5.Checkpoint.draw

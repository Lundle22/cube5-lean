import Cube5.Joint
import Cube5.SpanFinal

namespace Cube5.SpanRoute
open CenterTriangle Sharp.Seat Network

theorem branch (checked : Span.Complete Span.space) : Joint.Branch Joint.early := by
  obtain ⟨es,grid,excluded⟩ := checked
  apply Joint.bridge grid
  intro xs needed _ bad
  obtain ⟨u,legal,hole⟩ := bad
  have calm := needed.2.2.2.2.1
  have free : Free (On (xs ++ base)) (On (41 :: before)) u :=
    ⟨legal.1,fun m => legal.2 (List.mem_cons_of_mem _ m)⟩
  exact False.elim (calm u free (Span.dead excluded hole))

theorem anchor (checked : Span.Complete Span.space) : Sharp.Anchor :=
  Narrow.anchors Joint.passed (Joint.rest (branch checked))

theorem draw (checked : Span.Complete Span.space)
    (main : Orbit.Reduced thin goal) (normal : CenterPushN.Jobs)
    (one : SPushFix.Pending) : ∀ p, DrawAt p :=
  Joint.draw main normal (branch checked) one

end Cube5.SpanRoute
#print axioms Cube5.SpanRoute.anchor
#print axioms Cube5.SpanRoute.draw

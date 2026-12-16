import Cube5.SpanRoute
import Cube5.SpanProof

namespace Cube5.FinalAnchor
open CenterTriangle

theorem anchor : Sharp.Anchor := SpanRoute.anchor Network.Span.all

theorem draw (main : Orbit.Reduced thin goal) (normal : CenterPushN.Jobs)
    (one : SPushFix.Pending) : ∀ p, DrawAt p :=
  SpanRoute.draw Network.Span.all main normal one

end Cube5.FinalAnchor
#print axioms Cube5.FinalAnchor.anchor
#print axioms Cube5.FinalAnchor.draw
#check Cube5.FinalAnchor.draw

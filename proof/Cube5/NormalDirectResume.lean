import Cube5.NormalDirect
import Cube5.CenterPushResumeNormal

namespace Cube5.NormalDirect
open CenterTriangle CenterPush Delay CenterPushN Resume

/-- The original 742-seat family is unchanged. Only the off-center handoff differs. -/
theorem resume {leaf : Pred} {r : Rule} (verify : ∀ {x o}, leaf x o → Answer x o)
    (jobs : Resume.Remaining leaf r normalStart base)
    (extras : ∀ c ∈ cases42, Answer (On (91 :: c.1)) (On (c.2 :: pieces))) : Jobs := by
  refine ⟨?_,extras⟩
  intro a b chosen
  obtain ⟨s,calm⟩ :=
    (reuseSeat% Cube5.CenterPushResumeNormal Cube5.Resume.seat_ok) chosen
  exact begin_at verify jobs s (by simp) calm (fun p _ => ⟨p,a,b,rfl,chosen⟩)

end Cube5.NormalDirect
#print axioms Cube5.NormalDirect.resume

import Cube5.FinalAnchor
import Cube5.OutsideVerified
import Cube5.NormalDirectResume
import Cube5.CenterPushJoined
import Cube5.NormalBatch

namespace Cube5.CenterOnly
open CenterTriangle CenterPushN

def Seats : Prop := ∀ x y, chosen x y = true → Done [x,y,62]

theorem ordinary (seats : Seats) : NormalDirect.Jobs := ⟨seats,NormalBatch.extras⟩

theorem center (main : Main) (seats : Seats) : CenterDefense :=
  NormalDirect.center main (ordinary seats) FinalAnchor.anchor Sharp.lateChecked

theorem draw (main : Orbit.Reduced thin goal) (seats : Seats) : ∀ p, DrawAt p :=
  draw_of_branches (center (full main) seats) OutsideVerified.defense

theorem resumed {r s : CenterPush.Rule} (main : Resume.MainJobs r)
    (normal : Resume.NormalJobs s) : ∀ p, DrawAt p :=
  draw_of_branches (NormalDirect.center (Resume.main_checked main)
    (NormalDirect.resume (Resume.library_sound Resume.normalTable_ok) normal NormalBatch.extras)
    FinalAnchor.anchor Sharp.lateChecked) OutsideVerified.defense

end Cube5.CenterOnly

#print axioms Cube5.CenterOnly.draw
#check Cube5.CenterOnly.draw


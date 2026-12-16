import Cube5.CenterPushNRows0
import Cube5.CenterPushNRows1
import Cube5.CenterPushNRows2
import Cube5.CenterPushNRows3
import Cube5.CenterPushNRows4
import Cube5.CenterPushNRows5
import Cube5.CenterPushNRows6
import Cube5.CenterPushNLines

namespace Cube5.CenterPushN
open CenterTriangle Book

private def starts : List Cell := [1,2,4,6,7,8,9,12,14,31,32,33,34,37,38,39,44,49,64,74,124]

private def moves : List (Cell × List CubeMove) := [
  (1,[]),
  (1,[]),
  (2,[]),
  (1,[.inner]),
  (4,[]),
  (1,[.swapXY]),
  (6,[]),
  (7,[]),
  (8,[]),
  (9,[]),
  (2,[.swapXY]),
  (7,[.swapXY]),
  (12,[]),
  (7,[.inner,.swapXY]),
  (14,[]),
  (1,[.inner,.swapXY]),
  (8,[.inner]),
  (7,[.inner]),
  (6,[.inner]),
  (9,[.inner]),
  (4,[.swapXY]),
  (9,[.swapXY]),
  (14,[.swapXY]),
  (9,[.inner,.swapXY]),
  (1,[]),
  (1,[.swapXY,.swapYZ]),
  (6,[.swapYZ]),
  (7,[.swapYZ]),
  (8,[.swapYZ]),
  (9,[.swapYZ]),
  (6,[.swapYZ,.swapXY]),
  (31,[]),
  (32,[]),
  (33,[]),
  (34,[]),
  (7,[.swapYZ,.swapXY]),
  (32,[.swapXY]),
  (37,[]),
  (38,[]),
  (39,[]),
  (8,[.swapYZ,.swapXY]),
  (33,[.swapXY]),
  (38,[.swapXY]),
  (33,[.inner,.swapXY,.swapYZ]),
  (44,[]),
  (9,[.swapYZ,.swapXY]),
  (34,[.swapXY]),
  (39,[.swapXY]),
  (44,[.swapXY]),
  (49,[]),
  (2,[.swapXY,.swapYZ]),
  (7,[.swapXY,.swapYZ]),
  (12,[.swapYZ]),
  (7,[.inner,.swapXY,.swapYZ]),
  (14,[.swapYZ]),
  (7,[.swapXY,.swapYZ,.swapXY]),
  (32,[.swapXY,.swapYZ]),
  (37,[.swapYZ]),
  (38,[.swapYZ]),
  (39,[.swapYZ]),
  (12,[.swapYZ,.swapXY]),
  (37,[.swapYZ,.swapXY]),
  (1,[]),
  (37,[.inner,.swapYZ,.swapXY]),
  (64,[]),
  (7,[.inner,.swapXY,.swapYZ,.swapXY]),
  (38,[.inner,.swapYZ]),
  (37,[.inner,.swapYZ]),
  (32,[.inner,.swapXY,.swapYZ]),
  (39,[.inner,.swapYZ]),
  (14,[.swapYZ,.swapXY]),
  (39,[.swapYZ,.swapXY]),
  (64,[.swapXY]),
  (39,[.inner,.swapYZ,.swapXY]),
  (74,[]),
  (1,[.inner,.swapXY,.swapYZ]),
  (8,[.inner,.swapYZ]),
  (7,[.inner,.swapYZ]),
  (6,[.inner,.swapYZ]),
  (9,[.inner,.swapYZ]),
  (8,[.inner,.swapYZ,.swapXY]),
  (33,[.swapXY,.swapYZ]),
  (38,[.inner,.swapXY]),
  (33,[.inner,.swapXY]),
  (44,[.inner]),
  (7,[.inner,.swapYZ,.swapXY]),
  (38,[.inner]),
  (37,[.inner]),
  (32,[.inner,.swapXY]),
  (39,[.inner]),
  (6,[.inner,.swapYZ,.swapXY]),
  (33,[.inner]),
  (32,[.inner]),
  (31,[.inner]),
  (34,[.inner]),
  (9,[.inner,.swapYZ,.swapXY]),
  (44,[.inner,.swapXY]),
  (39,[.inner,.swapXY]),
  (34,[.inner,.swapXY]),
  (49,[.inner]),
  (4,[.swapXY,.swapYZ]),
  (9,[.swapXY,.swapYZ]),
  (14,[.swapXY,.swapYZ]),
  (9,[.inner,.swapXY,.swapYZ]),
  (1,[]),
  (9,[.swapXY,.swapYZ,.swapXY]),
  (34,[.swapXY,.swapYZ]),
  (39,[.swapXY,.swapYZ]),
  (44,[.swapXY,.swapYZ]),
  (49,[.swapYZ]),
  (14,[.swapXY,.swapYZ,.swapXY]),
  (39,[.swapXY,.swapYZ,.swapXY]),
  (64,[.swapXY,.swapYZ]),
  (39,[.inner,.swapXY,.swapYZ,.swapXY]),
  (74,[.swapYZ]),
  (9,[.inner,.swapXY,.swapYZ,.swapXY]),
  (44,[.inner,.swapXY,.swapYZ]),
  (39,[.inner,.swapXY,.swapYZ]),
  (34,[.inner,.swapXY,.swapYZ]),
  (49,[.inner,.swapYZ]),
  (1,[]),
  (49,[.swapYZ,.swapXY]),
  (74,[.swapYZ,.swapXY]),
  (49,[.inner,.swapYZ,.swapXY]),
  (124,[])]

set_option maxHeartbeats 6000000 in
private theorem complete :
    ∀ x : Cell, x ∉ [0,62,24,104,120] →
      let m := moves[x.val]?.getD (1,[])
      m.1 ∈ starts ∧ act m.2 0 = 0 ∧ act m.2 62 = 62 ∧ act m.2 m.1 = x := by
  decide +kernel

private theorem orbit (main : Main) (jobs : Supply) {x : Cell} (ok : x ∈ starts) : Second x := by
  simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact second1 main jobs
  · exact second2 main jobs
  · exact second4 main jobs
  · exact second6 main jobs
  · exact second7 main jobs
  · exact second8 main jobs
  · exact second9 main jobs
  · exact second12 main jobs
  · exact second14 main jobs
  · exact second31 main jobs
  · exact second32 main jobs
  · exact second33 main jobs
  · exact second34 main jobs
  · exact second37 main jobs
  · exact second38 main jobs
  · exact second39 main jobs
  · exact second44 main jobs
  · exact second49 main jobs
  · exact second64 main jobs
  · exact second74 main jobs
  · exact second124 main jobs

/-- For X2 outside the three exceptional corners, the response to X3
    chooses an orientation of the target triangle depending on both marks. -/
theorem ordinary (main : Main) (jobs : Jobs) {x : Cell} (free : x ∉ [0,62,24,104,120]) :
    Second x := by
  let m := moves[x.val]?.getD (1,[])
  have h : m.1 ∈ starts ∧ act m.2 0 = 0 ∧ act m.2 62 = 62 ∧ act m.2 m.1 = x :=
    complete x free
  exact (orbit main (fun _ _ a => pair jobs a) h.1).send m.2 h.2

/-- 742 center-containing four-mark defenses and 26 line triples suffice
    together with the main board and the independent exceptional branch. -/
theorem center (main : Main) (jobs : Jobs) (anchor : Sharp.Anchor) (late : Sharp.Late) :
    CenterDefense := by
  unfold CenterDefense
  rw [one_on,one_on]
  apply short_step (by simp)
  intro x hx ox
  by_cases special : x ∈ [24,104,120]
  · exact Sharp.special main anchor late special
  exact ordinary main jobs (by simpa only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    using (show x ≠ 0 ∧ x ≠ 62 ∧ x ∉ [24,104,120] from
      ⟨fun h => ox (by simp [h]),fun h => hx (by simp [h]),special⟩))

end Cube5.CenterPushN

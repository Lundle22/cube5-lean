import Cube5.MainForcedTable
import Cube5.SPushMainForcedOff
import Cube5.MTFinish0
import Cube5.MTFinish1
import Cube5.MTFinish2
import Cube5.MTFinish3
import Cube5.MTFinish4
import Cube5.MTFinish5
import Cube5.MTFinish6
import Cube5.MTFinish7
namespace Cube5.MainForced
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
theorem blocked : Urgent := by
  apply complete
  intro pair h
  rcases List.mem_cons.mp h with rfl | h
  · exact inside MainTriples.main0 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact inside MainTriples.main1 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact inside MainTriples.main2 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact inside MainTriples.main3 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact inside MainTriples.main4 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact inside MainTriples.main5 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact inside MainTriples.main6 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact inside MainTriples.main7 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case0 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case1 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case2 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case3 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case4 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case5 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case6 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case7 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case8 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case9 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case10 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case11 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case12 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case13 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case14 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case15 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case16 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case17 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case18 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case19 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case20 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case21 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case22 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case23 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case24 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case25 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case26 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case27 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case28 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case29 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case30 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case31 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case32 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case33 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case34 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case35 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case36 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case37 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case38 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case39 (by decide +kernel)
  rcases List.mem_cons.mp h with rfl | h
  · exact outside MainForcedOff.case40 (by decide +kernel)
  contradiction

theorem quiet (work : Calm) : CenterTriangle.Main := main blocked work

end Cube5.MainForced
#print axioms Cube5.MainForced.blocked
#print axioms Cube5.MainForced.quiet
#check Cube5.MainForced.quiet

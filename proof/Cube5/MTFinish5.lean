import Cube5.MTScatter5
import Cube5.NetStampTripleDone
import Cube5.MTApply5_102
import Cube5.MTApply5_11
import Cube5.MTApply5_115
import Cube5.MTApply5_120
import Cube5.MTApply5_31
import Cube5.MTApply5_51
import Cube5.MTApply5_61
import Cube5.MTApply5_81
noncomputable section
namespace Cube5.MainTriples
open NetStamp Triple Book
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 20000

theorem main5 : Family [12,37,62,112] [87,0,24,33,91,104] := by
  apply Triple.finish [1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,88,89,90,92,93,94,95,96,97,98,99,100,101,102,103,105,106,107,108,109,110,111,113,114,115,116,117,118,119,120,121,122,123,124] _ (by decide +kernel)
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_2
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_3
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_4
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_3
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_10
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_11
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_2
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_15
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_16
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_11
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_20
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_15
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_10
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_25
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_26
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_27
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_28
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_29
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_32
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_28
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_32
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_27
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_41
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_26
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_25
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_50
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_51
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_52
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_53
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_54
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_55
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_56
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_57
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_58
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_53
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_60
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_61
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_57
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_52
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_65
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_66
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_61
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_56
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_51
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_70
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_65
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_60
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_55
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_50
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_75
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_76
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_77
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_78
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_79
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_80
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_81
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_82
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_83
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_78
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_85
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_86
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_82
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_77
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_90
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_86
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_81
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_76
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_95
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_90
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_85
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_80
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_75
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_100
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_101
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_102
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_103
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_105
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_106
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_107
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_108
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_103
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_110
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_111
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_107
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_102
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_115
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_116
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_111
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_106
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_101
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done5_120
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_115
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_110
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_105
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep5_1 (by decide +kernel) done5_100
  contradiction
end Cube5.MainTriples
#print axioms Cube5.MainTriples.main5

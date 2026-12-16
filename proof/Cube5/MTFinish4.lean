import Cube5.MTScatter4
import Cube5.NetStampTripleDone
import Cube5.MTApply4_102
import Cube5.MTApply4_120
import Cube5.MTApply4_25
import Cube5.MTApply4_36
import Cube5.MTApply4_55
noncomputable section
namespace Cube5.MainTriples
open NetStamp Triple Book
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 20000

theorem main4 : Family [12,37,62,87] [112,0,24,33,91,104] := by
  apply Triple.finish [1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,88,89,90,92,93,94,95,96,97,98,99,100,101,102,103,105,106,107,108,109,110,111,113,114,115,116,117,118,119,120,121,122,123,124] _ (by decide +kernel)
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_2
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_4
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_10
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_2
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_20
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_10
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_25
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_26
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_27
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_28
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_29
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_32
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_28
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_32
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_27
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_41
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_26
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_25
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_50
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_51
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_52
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_51
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_54
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_55
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_56
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_57
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_58
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_51
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_60
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_57
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_57
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_52
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_55
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_58
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_57
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_56
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_51
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_70
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_55
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_60
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_55
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_50
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_25
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_28
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_27
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_26
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_29
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_41
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_26
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_32
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_27
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_32
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_28
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_25
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_100
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_101
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_102
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_101
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_105
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_106
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_107
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_108
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_101
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_110
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_107
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_107
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_102
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_105
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_108
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_107
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep4_1 (by decide +kernel) done4_106
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_101
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done4_120
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep4_3 (by decide +kernel) done4_105
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_110
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_105
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep4_2 (by decide +kernel) done4_100
  contradiction
end Cube5.MainTriples
#print axioms Cube5.MainTriples.main4

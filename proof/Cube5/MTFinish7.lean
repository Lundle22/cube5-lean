import Cube5.MTScatter7
import Cube5.NetStampTripleDone
import Cube5.MTApply7_107
import Cube5.MTApply7_120
import Cube5.MTApply7_26
import Cube5.MTApply7_40
import Cube5.MTApply7_57
noncomputable section
namespace Cube5.MainTriples
open NetStamp Triple Book
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 20000

theorem main7 : Family [37,62,87,112] [12,0,24,33,91,104] := by
  apply Triple.finish [1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,88,89,90,92,93,94,95,96,97,98,99,100,101,102,103,105,106,107,108,109,110,111,113,114,115,116,117,118,119,120,121,122,123,124] _ (by decide +kernel)
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_2
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_4
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_10
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_2
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_20
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_10
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_25
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_26
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_27
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_28
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_29
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_32
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_28
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_32
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_27
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_41
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_26
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_25
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_50
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_51
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_52
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_51
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_54
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_55
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_56
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_57
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_58
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_51
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_60
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_57
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_57
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_52
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_55
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_58
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_57
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_56
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_51
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_70
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_55
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_60
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_55
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_50
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_25
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_28
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_27
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_26
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_29
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_41
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_26
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_32
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_27
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_32
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_28
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_25
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_100
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_101
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_102
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_101
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_105
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_106
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_107
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_108
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_101
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_110
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_107
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_107
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_102
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_105
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_108
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_107
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep7_1 (by decide +kernel) done7_106
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_101
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done7_120
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY,.inner] keep7_3 (by decide +kernel) done7_105
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_110
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_105
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipY,.swapXY] keep7_2 (by decide +kernel) done7_100
  contradiction
end Cube5.MainTriples
#print axioms Cube5.MainTriples.main7

import Cube5.MTScatter0
import Cube5.NetStampTripleDone
import Cube5.MTApply0_11
import Cube5.MTApply0_124
import Cube5.MTApply0_34
import Cube5.MTApply0_42
import Cube5.MTApply0_64
noncomputable section
namespace Cube5.MainTriples
open NetStamp Triple Book
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 20000

theorem main0 : Family [2,32,62,92] [122,0,24,33,91,104] := by
  apply Triple.finish [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,93,94,95,96,97,98,99,100,101,102,103,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,123,124] _ (by decide +kernel)
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_4
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_9
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_10
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_11
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_12
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_11
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_14
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_9
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_20
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_21
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_22
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_21
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_9
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_34
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_37
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_38
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_39
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_41
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_42
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_41
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_44
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_46
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_47
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_48
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_49
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_10
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_11
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_12
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_11
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_14
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_37
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_38
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_39
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_60
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_61
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_61
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_64
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_38
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_37
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_39
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_70
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_71
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_72
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_71
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_74
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_9
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_41
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_42
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_41
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_44
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_38
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_37
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_39
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_34
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_48
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_47
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_46
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_49
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_20
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_21
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_22
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_21
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_46
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_47
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_48
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_49
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_70
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_71
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_72
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_71
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep0_2 (by decide +kernel) done0_74
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_48
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_47
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_46
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep0_3 (by decide +kernel) done0_49
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_120
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_121
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep0_1 (by decide +kernel) done0_121
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done0_124
  contradiction
end Cube5.MainTriples
#print axioms Cube5.MainTriples.main0

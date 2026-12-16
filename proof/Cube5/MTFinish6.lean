import Cube5.MTScatter6
import Cube5.NetStampTripleDone
import Cube5.MTApply6_10
import Cube5.MTApply6_121
import Cube5.MTApply6_124
import Cube5.MTApply6_30
import Cube5.MTApply6_38
import Cube5.MTApply6_45
import Cube5.MTApply6_61
noncomputable section
namespace Cube5.MainTriples
open NetStamp Triple Book
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 20000

theorem main6 : Family [32,62,92,122] [2,0,24,33,91,104] := by
  apply Triple.finish [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,93,94,95,96,97,98,99,100,101,102,103,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,123,124] _ (by decide +kernel)
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_4
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_9
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_10
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_11
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_12
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_11
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_14
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_9
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_20
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_21
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_22
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_21
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_9
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_34
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_37
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_38
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_39
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_41
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_42
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_41
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_44
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_46
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_47
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_48
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_49
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_10
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_11
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_12
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_11
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_14
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_37
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_38
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_39
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_60
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_61
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_61
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_64
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_38
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_37
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_39
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_70
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_71
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_72
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_71
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_74
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_9
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_41
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_42
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_41
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_44
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_38
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_37
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_39
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_34
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_48
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_47
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_46
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_49
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_20
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_21
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_22
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_21
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_46
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_47
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_48
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_49
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_70
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_71
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_72
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_71
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep6_2 (by decide +kernel) done6_74
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_48
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_47
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_46
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ,.inner] keep6_3 (by decide +kernel) done6_49
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_120
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_121
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep6_1 (by decide +kernel) done6_121
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done6_124
  contradiction
end Cube5.MainTriples
#print axioms Cube5.MainTriples.main6

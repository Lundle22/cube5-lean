import Cube5.MTScatter2
import Cube5.NetStampTripleDone
import Cube5.MTApply2_105
import Cube5.MTApply2_112
import Cube5.MTApply2_124
import Cube5.MTApply2_21
import Cube5.MTApply2_29
import Cube5.MTApply2_38
import Cube5.MTApply2_44
import Cube5.MTApply2_50
import Cube5.MTApply2_58
import Cube5.MTApply2_71
import Cube5.MTApply2_8
noncomputable section
namespace Cube5.MainTriples
open NetStamp Triple Book
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 20000

theorem main2 : Family [10,36,62,88] [114,0,24,33,91,104] := by
  apply Triple.finish [1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,34,35,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,89,90,92,93,94,95,96,97,98,99,100,101,102,103,105,106,107,108,109,110,111,112,113,115,116,117,118,119,120,121,122,123,124] _ (by decide +kernel)
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_2
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_4
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_9
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_11
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_12
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_11
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_14
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_9
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_20
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_21
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_22
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_21
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_25
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_26
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_27
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_28
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_29
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_32
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_34
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_37
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_38
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_39
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_41
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_42
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_43
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_44
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_46
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_47
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_48
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_49
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_50
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_51
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_52
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_51
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_54
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_55
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_56
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_57
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_58
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_59
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_60
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_61
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_61
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_64
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_55
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_58
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_57
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_56
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_59
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_70
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_71
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_72
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_71
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_74
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_25
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_28
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_27
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_26
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_29
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_43
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_42
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_41
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_44
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_38
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_37
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_39
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_32
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_34
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_48
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_47
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_46
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_49
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_100
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_101
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_102
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_101
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_105
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_106
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_107
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_108
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_109
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_110
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_111
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_112
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_111
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_105
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_108
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_107
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_106
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_109
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_120
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_121
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_122
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.inner] keep2_1 (by decide +kernel) done2_121
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done2_124
  contradiction
end Cube5.MainTriples
#print axioms Cube5.MainTriples.main2

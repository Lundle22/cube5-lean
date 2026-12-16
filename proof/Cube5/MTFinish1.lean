import Cube5.MTScatter1
import Cube5.NetStampTripleDone
import Cube5.MTApply1_121
import Cube5.MTApply1_124
import Cube5.MTApply1_17
import Cube5.MTApply1_30
import Cube5.MTApply1_39
import Cube5.MTApply1_45
import Cube5.MTApply1_63
import Cube5.MTApply1_70
import Cube5.MTApply1_9
import Cube5.MTApply1_94
noncomputable section
namespace Cube5.MainTriples
open NetStamp Triple Book
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 20000

theorem main1 : Family [2,32,62,122] [92,0,24,33,91,104] := by
  apply Triple.finish [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,93,94,95,96,97,98,99,100,101,102,103,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,123,124] _ (by decide +kernel)
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_3
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_4
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_9
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_10
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_11
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_12
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_13
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_14
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_15
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_16
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_17
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_18
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_19
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_20
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_21
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_22
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_23
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_9
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_34
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_37
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_38
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_39
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_41
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_42
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_43
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_44
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_46
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_47
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_48
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_49
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_10
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_11
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_12
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_13
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_14
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_36
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_37
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_38
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_39
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_60
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_61
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_63
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_64
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_65
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_66
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_67
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_68
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_69
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_70
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_71
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_72
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_73
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_74
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_15
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_16
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_17
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_18
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_19
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_41
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_42
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_43
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_44
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_65
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_66
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_67
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_68
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_69
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_90
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_93
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_94
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_95
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_96
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_97
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_98
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_99
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_20
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_21
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_22
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_23
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_46
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_47
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_48
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_49
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_70
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_71
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_72
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_73
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_74
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_95
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_96
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_97
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_98
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.swapYZ] keep1_1 (by decide +kernel) done1_99
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_120
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_121
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_123
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done1_124
  contradiction
end Cube5.MainTriples
#print axioms Cube5.MainTriples.main1

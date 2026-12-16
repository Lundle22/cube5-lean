import Cube5.MTScatter3
import Cube5.NetStampTripleDone
import Cube5.MTApply3_11
import Cube5.MTApply3_110
import Cube5.MTApply3_120
import Cube5.MTApply3_21
import Cube5.MTApply3_32
import Cube5.MTApply3_46
import Cube5.MTApply3_60
import Cube5.MTApply3_80
noncomputable section
namespace Cube5.MainTriples
open NetStamp Triple Book
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 20000

theorem main3 : Family [10,36,62,114] [88,0,24,33,91,104] := by
  apply Triple.finish [1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,34,35,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,89,90,92,93,94,95,96,97,98,99,100,101,102,103,105,106,107,108,109,110,111,112,113,115,116,117,118,119,120,121,122,123,124] _ (by decide +kernel)
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_2
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_3
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_4
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_9
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_11
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_12
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_13
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_14
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_15
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_16
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_17
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_18
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_9
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_20
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_21
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_22
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_23
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_25
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_26
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_27
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_28
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_32
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_16
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_37
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_38
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_11
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_31
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_42
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_43
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_6
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_46
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_47
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_48
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_21
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_50
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_27
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_52
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_53
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_2
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_55
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_42
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_57
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_58
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_17
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_60
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_37
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_63
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_12
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_65
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_32
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_57
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_68
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_7
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_70
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_47
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_72
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_73
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_22
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_75
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_28
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_53
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_78
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_3
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_80
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_43
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_68
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_83
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_18
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_85
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_38
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_63
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_13
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_90
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_58
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_83
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_8
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_95
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_48
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_73
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_98
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_23
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_100
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_25
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_50
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_75
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_105
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_40
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_65
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_90
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_15
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_110
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_35
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_60
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_85
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_105
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_30
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_55
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_80
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_5
  rcases List.mem_cons.mp mem with rfl | mem
  · exact done3_120
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_45
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_70
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_95
  rcases List.mem_cons.mp mem with rfl | mem
  · exact doneMap [.flipX,.flipZ,.swapXY,.swapYZ,.swapXY,.inner] keep3_1 (by decide +kernel) done3_20
  contradiction
end Cube5.MainTriples
#print axioms Cube5.MainTriples.main3

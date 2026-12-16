import Cube5.MixedLateL49_90_94
import Cube5.MixedLateL90_94_99
import Cube5.MixedLateL92_94_101
import Cube5.MixedLateL92_94_95
import Cube5.MixedLateM_0
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def afterBits133 : Nat := gridNum% "49/90/94;90/94/99;92/94/95;92/94/101;19/59,57,56/85,29,26,70,55,45,38,37,25,60,35/95,8,6,99,88,81,78,30,5,98,97,80,75;22/48/66,29,26,85,45,35,25,8,6,60,50,30,5,57,55,54,53,56,51/79,37,36,12,10,94,92,38,13,90,88,80,78,95,83;9,8,6/78,32,7,58,57,70,55,49,46,45,38,36,25,60,47,37,35,30,29,26,22,17,5,85,80,27,2,77,75/114/120;3/22/38,37,36/80,94,90,29,26,97,92,45,25,8,6,84,82,30,5/96;43,68,67,19,18/61,45,25,105,60,35,30,29,26,96,86,70,55,52,28,12,10,8,5,76,58,57,54,50,38,37,11,6,1,111,101,56,51,36,21/84/114/122,107,102;92,58,56,82,57,8,6,69,44,37,32,22,19,18,7,94,90,42,17/103/111,27,2,117,102,29,26,109,107,98,78,45,30,25,12,11,5,120,105,89,88,85,38,35,10,114,110,86,36;16/73/81,8,6,58,56,30,29,26,5,70,55,45,38,36,25,60,35,89,85,99,96,86,75/109/114;15,66,56,61,42,36,32,7,2,38,37,12,11,35,10,70,60,45,25,65,40/21,16,1/103,123,113/107,8,6,58,55,30,5,108,105,82,57;3,9,6,8/23,12,10,13/58,7,57,56/105,70,55,54,50,45,38,37,30,26,25,114,112,111,106,83,82,60,52,35,28,110,100,80,5/109,32,108,107;19/99/109/120,114,113,111,61,38,36,110,35,11,10,70,60,22,12,102,54,50,45,29,26,25,8,6,2,52,30,28,5,105,100;24,74,49/103/109/110,38,35,42,37,29,26,57,45,32,25,8,6,58,56,30,22,7,5,70,55,14,12,60,10/114/116;16/38,37,36/73/87,51,50,100,52,8,6,58,57,30,28,26,5,70,55,45,25,60,35,86,85/102;3/8,45,25,105,30,6,5/23/82,49,39,22,7,102,38,36,29,26,2,58,56,37,27,57,32/98/120;23/38,37,36/58,57,56/72/97,54,52,70,50,45,29,26,25,55,30,28,4,84,80,78,76,82,77;1/23/49/112/121,71,46;38,36/39,37/96,58,57,29,26,70,55,45,25,8,6,60,35,30,5,85,80,99,95/117/119"
theorem afterSafe133 : Book [91,124,93] [20,33,31,0,62] afterBits133 :=
  computed (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedL49_90_94) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedL90_94_99)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedL92_94_95) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedL92_94_101) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedM_0)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedM_1) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedM_2)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedM_3) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedM_4) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedM_5))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedM_6) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedM_7)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedM_8) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedM_9) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedM_10)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedM_11) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedM_12)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedM_13) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedM_14) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedM_15)))))) (by decide +kernel)

end Cube5.Mixed

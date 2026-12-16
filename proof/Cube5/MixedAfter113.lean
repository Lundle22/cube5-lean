import Cube5.MixedLateD19_67_115
import Cube5.MixedLateD72_92_94
import Cube5.MixedLateD90_94_97
import Cube5.MixedLateD92_94_114
import Cube5.MixedLateD92_94_122
import Cube5.MixedLateH
import Cube5.MixedLateI_0
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def afterBits113 : Nat := gridNum% "90/94/97;92/94/122;19/67/115;72/92/94;92/94/114;4/92/94;42/58,57,56/65,101,1,51,50,8,6,80,59,54,5,69,68,60,55/87,29,26,18,3,37,36,30,25,13,12,35,10,89,85,77/97,82/114;14,70,50,30,25,60,35,12,10/38,37,36/51,114,110,109,108,8,6,120,112,106,105,80,29,26,5,100,57,55,28,66,56,52/53,54;14,96,71,82,77,46,45,37,32,29,26,102,97,47,38,36,30,27,25,60,35,22,2,12,10/53,120,107,49,48,24,7,74,72,58,57,70,55,54,50/81,109,108,8,6,105,5,84,80;3,46,45,47,30,25,22,97,82,60,38,36,35,29,26,102,77,37,27,13,10,57,32,12,2,7,6,18,8/59,58,56/73/81,55,5,84,80/108;4,22,7,102,54,50,29,26,2,52,28/81,105,100,110,60,36,35,58,55,45,37,27,25,8,6,57,32,30,5,82,80/97,89,84,83,79,96,95/109;3,70,50,45,25,89,85,60,55,35,30,22,2,88,38,12,10,6,5,13,8/39,59,56,57,7,32,27,37,36/111/114;19,118,106,119,117,105,100,115,67/59,101,71,56,22,21,2,61,36,12,10,39,38,11,1,110,45,35,25,8,6,60,50,30,5,58,55/79/90;17,71,66,118,102,58,56,26,25,18,2,57,44,43,37,32,27,8,6,117,42,22,7/79/86,55,54,51,5,65,50,45,38,36,30,60,35,88,85/109/121;22,61,51,80,56,55,30,21,1,82,57,6,5,12,7/70,45,25,35,10,60,50/72/86;17,30,25,102,58,56,36,35,29,26,2,94,90,57,37,32,27,8,6,92,42,22,7/79,114,111,70,65,110,60,55,5,85,80,95,83/98;24/36/65,45,25,30,5,58,55,54,50,116,56,51,16,70,69,66,60/97,37,32,29,26,22,12,8,6,57,27,7,2,82,77;8,29,26,45,25,80,30,6,5/14,100,28,102,52,17,2,12,10/53,58,56,70,55,54,50/111,57,7,32,27,38,37,120,105,60,35,114,110;3/22,102,29,26,2,58,56,37,27,57,32,8,6,17,7/73/120,100,28,54,52,55,50,45,38,36,25,109,107,60,35,30,5,110,105/123;11,45,25,8,6,60,35,7,2,12,10/49,48,46/72,56,30,5,55,50,74,70,22/104,38,36,39,14,114,109/122,58,82,57,37,32,117,107,47"
theorem afterSafe113 : Book [91,124,93] [20,33,31,0,62] afterBits113 :=
  computed (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedD90_94_97) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedD92_94_122)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedD19_67_115) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedD72_92_94) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedD92_94_114)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedH) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedI_0)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedI_1) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedI_2) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedI_3))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedI_4) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedI_5)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedI_6) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedI_7) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedI_8)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedI_9) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedI_10)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedI_11) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedI_12) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedI_13)))))) (by decide +kernel)

end Cube5.Mixed

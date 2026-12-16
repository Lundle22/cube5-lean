import Cube5.MixedLateD10_90_94
import Cube5.MixedLateD14_90_94
import Cube5.MixedLateD19_90_94
import Cube5.MixedLateD19_92_94
import Cube5.MixedLateD1_92_94
import Cube5.MixedLateD3_92_94
import Cube5.MixedLateD47_90_94
import Cube5.MixedLateD47_92_94
import Cube5.MixedLateD72_90_94
import Cube5.MixedLateF_8
import Cube5.MixedLateF_9
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def afterBits112 : Nat := gridNum% "19,117,42,17,16/48/108/114,8,6,58,57,30,29,26,5,70,55,45,25,60,35,37,36,12,10,39,14/115;11,60,45,25,10,70,50,36,35,30,5,58,55,37,27,57,32,8,6,22,9,7,4,14,12/34/79,66,56,29,26,100,54,51,28,52,2,78,77/114;1,21,16/24,114,73,71,39,8,6,74,49,14,9/61,30,5,70,55,45,25,60,42,35,32,27,22,7,2,58,57,38,37,12,10,66,56,36,11;19,114,109,119,44/34/115,68,63,32,26,25,22,7,2,58,57,42,27,18,12,10,3,70,55,45,40,38,37,36,13,8,6,113,111,60,35,30,5,110,105;11,51,50,68,67,58,57,55,52,29,28,25,5,98,78,70,66,65,56,45,30,26,14,4,1,101,88,85,61,60,38,37,35,9,8,86,36,21,12,10,6/22/64/79;11,103,53,50,3,112,106,52,28,105,100,114,110,123,113,109,108,47,22,122,107,58,56,42,37,30,29,26,5,102,70,57,55,45,38,36,32,27,25,8,6,60,35,7,2,12,10/79,87/83,99,96,95;58,57,56/64/99,97,96/108/116/117,30,29,26,5,70,55,45,38,37,25,60,35,12,10,8,6,14,9,19,15,42,17;14,13,12/50,49,48,38,37,45,35,9,8,110,58,57,30,10,5,60,55/72,74,70/104;19/113,123,108/115,122,107,102,89,85,2,114,87,77,39,37,27,22,7,82,38,36,32,14,12,8,6,118,59,57,35,30,29,26,18,10,5,68,66,60,55,45,25,65,40;11,22,17,13,12/90/94;19,60,35,22,12,10,8,6,2,17,16,14,9/26/43,57,38,36,7,106,100,45,37,32,25,118,68,42,40/115,58,56,30,5,70,55,117,116,65,15;1/92/94;3/92/94;10/90/94;14/90/94;19/90/94;19/92/94;47/90/94;47/92/94;72/90/94"
theorem afterSafe112 : Book [91,124,93] [20,33,31,0,62] afterBits112 :=
  computed (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedF_176) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedF_177)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedF_178) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedF_179) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedF_180)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedF_181) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedF_182)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedF_183) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedF_184) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedF_185))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedF_186) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedD1_92_94)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedD3_92_94) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedD10_90_94) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedD14_90_94)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedD19_90_94) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedD19_92_94)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedD47_90_94) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedD47_92_94) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedD72_90_94)))))) (by decide +kernel)

end Cube5.Mixed

import Cube5.TriBook
import Cube5.TriNumeral
import Cube5.FamilyLate6Special0
import Cube5.FamilyLate6Special1
import Cube5.FamilyLate6Special10
import Cube5.FamilyLate6Special11
import Cube5.FamilyLate6Special12
import Cube5.FamilyLate6Special13
import Cube5.FamilyLate6Special2
import Cube5.FamilyLate6Special3
import Cube5.FamilyLate6Special4
import Cube5.FamilyLate6Special5
import Cube5.FamilyLate6Special6
import Cube5.FamilyLate6Special7
import Cube5.FamilyLate6Special8
import Cube5.FamilyLate6Special9
import Cube5.FamilyLate6_78

namespace Cube5.TriGrid
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def cells6_24_41_126 : Nat := gridNum% "10/56,78,76,99,75,87,37,12,8,21,16,109,101,84,1,71,59,58,51,50/68,17,15,44,19,115,69,54,40,74,66,65/102/105,95,90,80,55/113;60/63/82,21,11,51,1,78,76,97,77;53/60/63/92,28,27,51,26,78,76,97,77;32,107,7,2/68,84,79,114,89,44,39,104,85,80,77,76,51,29,26,90,78,53,40,8,6,4,1,16,15,13,3,43,18/122,73,23,123,120,92;54/59/69,112,37,99,87,78,77,76,1,89,80,75,27,26,14,7,2,115,90,55,50,39,29,17,15,68,65,44,19;61/63/86/97;38,76,51,27,26,48,28/66/78,53,3/86,112,87,7,2,21,13,12,1,36,11/122;56/58/59;50/60/63;3/61/63;9/61/63;65/68/69;66/68/69;58/66/70;56/68/70;56/68/74;70/71/74;70/73/74;22/42/82;32/92/122;61/63/123"

theorem safe6_24_41_126 : Book [62,64,72,57,67] [41,24,0,91,83,100,52] cells6_24_41_126 :=
  computed (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_41_3150) (TriGrid.leaf Cube5.FamilyLate.T6_24_41_3151)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_41_3152) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_41_3153) (TriGrid.leaf Cube5.FamilyLate.T6_24_41_3154)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_41_3155) (TriGrid.leaf Cube5.FamilyLate.T6_24_41_3156)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_special0) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_special1) (TriGrid.leaf Cube5.FamilyLate.T6_special2))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_special3) (TriGrid.leaf Cube5.FamilyLate.T6_special4)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_special5) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_special6) (TriGrid.leaf Cube5.FamilyLate.T6_special7)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_special8) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_special9) (TriGrid.leaf Cube5.FamilyLate.T6_special10))) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_special11) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_special12) (TriGrid.leaf Cube5.FamilyLate.T6_special13)))))) (by decide +kernel)

end Cube5.TriGrid

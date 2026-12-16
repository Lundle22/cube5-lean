import Cube5.TriBook
import Cube5.TriNumeral
import Cube5.FamilyLate6_96

namespace Cube5.TriGrid
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def cells6_124_41_12 : Nat := gridNum% "9,28,27,29,4,69,54,109,59/24,99,93,90,75,85,79,77,35,114,110,76,26,111,101,121,46,22,21/68,115,40,19,15,118,18/89;24,80,5,55,50,90,65,117,115,116,108,106,101,121,104,89,79,46,39,21,20,14,4/68,69,66/78,51,26,77,76/82"

theorem safe6_124_41_12 : Book [62,64,72,57,67] [41,124,0,91,83,100,52] cells6_124_41_12 :=
  computed (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_124_41_300) (TriGrid.leaf Cube5.FamilyLate.T6_124_41_301)) (by decide +kernel)

end Cube5.TriGrid

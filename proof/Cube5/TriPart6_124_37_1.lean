import Cube5.TriBook
import Cube5.TriNumeral
import Cube5.FamilyLate6_96

namespace Cube5.TriGrid
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def cells6_124_37_1 : Nat := gridNum% "24,90,80,78,53,49,47,35,25,95,45,18,3,23,20/41,112,108,94,84,77,76,104,79,117,115,65,40,29,27,119,31,26,15/50;24,22,20/41,78,77,11,1,121,76,51,49,47,28,27,21,46,26/68,73,53;24,78,77,76,51,35,27,26,25,116,112,45,43,28,20,120,48,23,22/41,49,47,46,36/58;24,115,114,99,87,40,39,29,27,116,108,94,90,89,78,76,75,49,47,35,25,104,95,79,45,23,20,19,4/41/56,71,51"

theorem safe6_124_37_1 : Book [62,64,72,57,67] [37,124,0,91,83,100,52] cells6_124_37_1 :=
  computed (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_124_37_25) (TriGrid.leaf Cube5.FamilyLate.T6_124_37_26)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_124_37_27) (TriGrid.leaf Cube5.FamilyLate.T6_124_37_28))) (by decide +kernel)

end Cube5.TriGrid

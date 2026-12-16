import Cube5.TriBook
import Cube5.TriNumeral
import Cube5.FamilyLate6_97

namespace Cube5.TriGrid
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def cells6_24_124_1 : Nat := gridNum% "10/37,114,39,94,89,78,77,79,4,113,111,108,104,97,82,112,87/41/68;10/31,104,79,70,69,54,20,113,103,96,95,94,84,59,9,109,108,99,76,51,106,81,26/37,105,53,28,5,90,80,78,77,92,82,75,87,12/41,123,98,121,63,60,48,47,21,101,61,46;37,120,20,98,95,99,87,90,75,123,103,80,5,114,108,105,94,79,14,109,84,73,48,39,34,29,23,9,7,4,3,116,104,22,17,16,8,112,12/41,77,76,78,53,28,27,46,26/56"

theorem safe6_24_124_1 : Book [62,64,72,57,67] [124,24,0,91,83,100,52] cells6_24_124_1 :=
  computed (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_124_25) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_124_26) (TriGrid.leaf Cube5.FamilyLate.T6_24_124_27))) (by decide +kernel)

end Cube5.TriGrid

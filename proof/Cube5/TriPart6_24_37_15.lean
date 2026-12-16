import Cube5.TriBook
import Cube5.TriNumeral
import Cube5.FamilyLate6Special14
import Cube5.FamilyLate6_88

namespace Cube5.TriGrid
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def cells6_24_37_15 : Nat := gridNum% "41,109,9,99,84,89,14,90,76,65,51,39,35,32,30,29,28,27,25,44,40,31,26/50/105,78,77,85,75,80,5/113;41,78,77,84,79,114,89,49,40,39,35,34,30,27,25,43,42,31,26/56,12,8,98,47,45,20,96,46,71,51,50/74,118,117,115,90,73,66,65,53,69,68,54;41,59,58,80,55,48,45,35,32,30,27,25,43,40,31,26/66/78,77,76/119,89,47,14,90,65,49,39,116,115,44,19;41,124,104,89,14,114,88,36,31/48/56/73/90/110,112,111,86,60,38,10;41,45,35,27,25,42,40,31,26/50,65,55/88;41,78,77,76,51,89,27,26,14,55,49,39,35,25,5,48,47,34,30,46,31/74,65,50,71,70/82/90/117;41,77,76,55,50,16,12,78,61,60,48,47,28,23,8,63,45,43,38,35,3,33,30,27,25,31,26/74,69,54/106,121,116;17/41,119,104,90,85,114,89,77,75,115,76,69,51,49,39,35,30,27,25,19,15,44,40,31,26/74,59,54/123,103,78,47,45,43,28,48,23;33,35,25,43,38,32,30/41,78,53,101,28,27,1,31,26/55,77,76,90,75,80,5/87;41,89,84,99,87,80,75,49,47,95,45,20,11,8,1,114,78,77,18,16,14,76,69,51,39,35,30,29,27,25,19,44,40,36,26/58/118,108,103;41,90,75,120,95,85,61,60,35,25,13,11,3,110,86,73,49,45,23,103,78,77,53,48,38,101,76,28,27,31,26/68/88;41,27,26,35,25,42,40,36,31/68/70,6,1,96,21,73,71/117,78,77,76,51,111,101,90,65,116,115;41,77,76,114,89,80,75,27,26,115,90,49,47,45,39,35,25,46,44,40,31/68/102/119,103,78,84,34,13,3,59,54,18,15,69,19;6,114,89,49,39,104,29,76,51,12,4,16,1/41,48,47,45,35,32,30,27,25,81,31,26,21/74,69,59;33,123,47,45,23,48,43/41,90,80,76,75,119,104,103,78,114,89,59,54,28,27,69,49,39,35,25,19,15,44,40/63,61,60/68,115,66,65/87;41/61/63"

theorem safe6_24_37_15 : Book [62,64,72,57,67] [37,24,0,91,83,100,52] cells6_24_37_15 :=
  computed (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_37_375) (TriGrid.leaf Cube5.FamilyLate.T6_24_37_376)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_37_377) (TriGrid.leaf Cube5.FamilyLate.T6_24_37_378))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_37_379) (TriGrid.leaf Cube5.FamilyLate.T6_24_37_380)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_37_381) (TriGrid.leaf Cube5.FamilyLate.T6_24_37_382)))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_37_383) (TriGrid.leaf Cube5.FamilyLate.T6_24_37_384)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_37_385) (TriGrid.leaf Cube5.FamilyLate.T6_24_37_386))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_37_387) (TriGrid.leaf Cube5.FamilyLate.T6_24_37_388)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_37_389) (TriGrid.leaf Cube5.FamilyLate.T6_special14))))) (by decide +kernel)

end Cube5.TriGrid

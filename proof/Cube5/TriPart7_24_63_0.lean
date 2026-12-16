import Cube5.TriBook
import Cube5.TriNumeral
import Cube5.FamilyLate7_114
import Cube5.FamilyLate7_115

namespace Cube5.TriGrid
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def cells7_24_63_0 : Nat := gridNum% "56/60,103,97,82,3,99,81,78,77,33,28,18,15,93,80,75,44,43,19,115,90,69,68,65,55/61/73;13,49,37,115,95,90,68,43,40,80,55,18,15,107,105,84,44,26,19,9,1,119,109,77,76,114,103,89,78,23,14,11,3/60/61/73/97,92,82;60/61/102;60/61/65,19,17,115,15;8,107,105,116,108,73,23,123,120,96,76,26,21,121,101,89,39,114,111,92,85,80,53,42,3,119,117,115,113,103,90,44,40,118,93,55,30,19,15,18,13,7,5/60/61;38,90,80,109,87,75,55,9,5,107,105,99,84,78,77,69,59,113,108,79,54,49,45,44,35,23,13,103,29,25,3,43,28/58/60/61/71/117;12,45,35,32,30,38,33,27,25,105,78,55,28,23,7,5,3,16,8/47/50/58/60/61,81,21/73/92;10/60/61/73/92;60/61/69,59,54/88;22,103,101,40,26,21,15,3,1,121,94,90,80,78,76,73,48,46,34,13,11,119,114,98,96,87,79,75,44,14,4,99,89,69,54,105,84,59,55,9,5,17,7/60/61/92/107;23/60,109,84,9,7,105,40,15,5,65,55/61/92/110;38/60/61/66/122;41,12,7,5,4,93,90,87,80,23,8,124,109,89,78,76,75,14,3,105,104,79,55,49,39,38,35,28,25,51,33,30,29,27,1,31,26/47/58/60/61/73;35/60,115,105,40,5,65,55/61/70,103,78,13,3,123,90,80,23,95,74,73,20;2/58/60/61/117,7,5,11,6,115,105,55,40,26,1,106,90,80,77,76,31,81,75,113,111,87,37,112,107;9,105,55,7,5/58/60/61/86;27/36/58/60/61/123,103,53,13,3,73,23"

theorem safe7_24_63_0 : Book [62,64,72,52,67] [63,24,0,91,83,100,57] cells7_24_63_0 :=
  computed (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_63_0) (TriGrid.leaf Cube5.FamilyLate.T7_24_63_1)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_63_2) (TriGrid.leaf Cube5.FamilyLate.T7_24_63_3))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_63_4) (TriGrid.leaf Cube5.FamilyLate.T7_24_63_5)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_63_6) (TriGrid.leaf Cube5.FamilyLate.T7_24_63_7)))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_63_8) (TriGrid.leaf Cube5.FamilyLate.T7_24_63_9)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_63_10) (TriGrid.leaf Cube5.FamilyLate.T7_24_63_11))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_63_12) (TriGrid.leaf Cube5.FamilyLate.T7_24_63_13)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_63_14) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_63_15) (TriGrid.leaf Cube5.FamilyLate.T7_24_63_16)))))) (by decide +kernel)

end Cube5.TriGrid

import Cube5.TriBook
import Cube5.TriNumeral
import Cube5.FamilyLate6_98

namespace Cube5.TriGrid
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def cells6_24_61_0 : Nat := gridNum% "27/39,120,116,7,6,111,108,105,101,30,5,106,90,80,31,123,103,81,78,77,75,118,93,76,53,51,28,21,18,3,1,13,11,89,14/60/63/122;22/60/63/69,103,101,89,78,51,14,77,76,44,39,28,27,79,29,59,54/102;60/63/82;23,21,11,51,1,77,76,78,28,18,3/47/60/63/73/95,69,54,84,59,9,7,30,5,90,80/117;60/63/92,21,11,53,51,28,1,78,76,97,77/102;32/60,55/63/70,65/97,90,80,96,95;43/60/63/124,76,51,114,111,101,89,106,103,90,80,78,77,56,28,14,11,81,75,30,13,5,3,107,105,99,96,84,71,48,23,21,9,109,104,98,46;33,48,43/42/56/60/63/107;15,69,54,84,59,9,7,105,5,94,35,30,23,19,3,44,43,40,18,115,93,65,41/60/63/73/103,78,28/120;17/25,113,108,120,103,53,48,47,20,49,45,43,30,28,27/60/63/90;21,99,90,81,80,77,75,76,51,11,1/60/63/84/88,23,18,78,3,28,27,31,26,36,10;47/50/60/63/71;37,85,75,44,19,124,119,80,74,69,51,5,1,111,109,105,101,77,76,59,21,16,9,106,84,79,39,14,6,99,89,86,81,112,87/60/63;60/63/68;34,111,101,106,86,85,76,51,6,87,81,78,77,21,1,90,75,23,16,13,8,112,105,80,53,17,12,3,2,43,37,28,27,7,5,84,49,29,9/60/63/115;38,48,43/60/63/90/97/102;60/63/110,73,71,74,69,59,49,43,9,112,84,79,37,23,17,16,12,3,2,99,90,87,75,8,7,81,80,77,76,21,11,6,5,120,116,106,105,78,53,51,1,121,108,103,101,113,111;58,49,29,104,78,39,28,14,4,120,116,113,103,89,86,84,79,77,76,51,1,111,108,105,101,99,90,85,75,106,81,80,5,56,55/60/63;60/63/66/71"

theorem safe6_24_61_0 : Book [62,64,72,57,67] [61,24,0,91,83,100,52] cells6_24_61_0 :=
  computed (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_61_0) (TriGrid.leaf Cube5.FamilyLate.T6_24_61_1)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_61_2) (TriGrid.leaf Cube5.FamilyLate.T6_24_61_3))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_61_4) (TriGrid.leaf Cube5.FamilyLate.T6_24_61_5)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_61_6) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_61_7) (TriGrid.leaf Cube5.FamilyLate.T6_24_61_8))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_61_9) (TriGrid.leaf Cube5.FamilyLate.T6_24_61_10)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_61_11) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_61_12) (TriGrid.leaf Cube5.FamilyLate.T6_24_61_13)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_61_14) (TriGrid.leaf Cube5.FamilyLate.T6_24_61_15)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_61_16) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_61_17) (TriGrid.leaf Cube5.FamilyLate.T6_24_61_18)))))) (by decide +kernel)

end Cube5.TriGrid

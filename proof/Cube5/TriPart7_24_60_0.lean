import Cube5.TriBook
import Cube5.TriNumeral
import Cube5.FamilyLate7_113

namespace Cube5.TriGrid
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def cells7_24_60_0 : Nat := gridNum% "61/63/92/102,84,55,9,5,109,105,87,12,112,107;7/61/63/101,55,5,85,80,18,15,90,44,40,19,119,115,121,116,76,1;38/61/63/73/78;42/46,107,105,109,9,90,85,74,59,80,69,65,55,44,40,21,19,15,11,7,5,16,8,124,20/61/63;61/63/77,78,76/111/113;49,107,105,106,81,80,55,6,5,84,12,9,8,74,71,70,59,17,16,73,69,43,41,23,19,48,47,44,39/61/63;42/61/63/82,121,101,106,81,7,5,21,6,105,55,51,1,85,80,77,76,112,99,75,12,97,87;45,40,35/58/61/63/92/108,27,25,36,32,30,26,90,85,81,31,121,106,80,55,116,113,112,107,105,103;35/61/63,53/68,69,66,58;61/63/89,14/114,39/122;2/55/61/63;61/63/92/95,7,5,84,9,69,59,54,51,50,35,25,4,78,53,32,30,29,27,49,47,33,28,105,55,48,23,98,96,85,80;35/41/61/63/86;42/61/63/89,39,14/94,44,19;61/63/73/123,115,65,90,85,80,55,107,105,108,103;22,112,37,12,7/61/63;10/61/63/79,49,29,44,19,69,59,54,4;13/61/63/92/110,89,39,114,113;61/63/93,73,71,74,69,7,5,89,59,39,9,114,109,95,85,80,55,23,13,120,107,105,104,90,78,65,35,30,3,116,115,108,103,42,40,118,43;56/61/63/65/78/92/116;34,29,27,51,26,117,112,92,78,76,65,40,12,118,115,114,109,107,105,90,87,85,75,53,50,17,15,119,106,89,81,80,69,55,54,19,14,59,44,39,31,30,9/61/63;61/63/88,9,8,55,40,15,5,90,80,39,14,89,85"

theorem safe7_24_60_0 : Book [62,64,72,52,67] [60,24,0,91,83,100,57] cells7_24_60_0 :=
  computed (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_60_0) (TriGrid.leaf Cube5.FamilyLate.T7_24_60_1)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_60_2) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_60_3) (TriGrid.leaf Cube5.FamilyLate.T7_24_60_4)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_60_5) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_60_6) (TriGrid.leaf Cube5.FamilyLate.T7_24_60_7))) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_60_8) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_60_9) (TriGrid.leaf Cube5.FamilyLate.T7_24_60_10))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_60_11) (TriGrid.leaf Cube5.FamilyLate.T7_24_60_12)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_60_13) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_60_14) (TriGrid.leaf Cube5.FamilyLate.T7_24_60_15)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_60_16) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_60_17) (TriGrid.leaf Cube5.FamilyLate.T7_24_60_18))) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_60_19) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_60_20) (TriGrid.leaf Cube5.FamilyLate.T7_24_60_21)))))) (by decide +kernel)

end Cube5.TriGrid

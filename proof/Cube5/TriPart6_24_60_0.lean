import Cube5.TriBook
import Cube5.TriNumeral
import Cube5.FamilyLate6Special15
import Cube5.FamilyLate6Special16
import Cube5.FamilyLate6_97
import Cube5.FamilyLate6_98

namespace Cube5.TriGrid
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def cells6_24_60_0 : Nat := gridNum% "17/45,40,35/61/63/94,30,5,112,85,80,53,37,28,87,78,77,75,99,79/122;27,105,80,17,2,7,5,89,23,20,16,14,8,79,49,39,4,3,29,28/61,90,85,77,99,75,74,81,56,51,21/63,76,78,69,65,50,68,53;11,101,76,21,1/61/63,85,80,90,59,54,44,19,15,103,78,74,69,65,50,68,53;13,23,18/61/63/70;17,7,2/61/63,53/73,89,14,85,80,49,39,90,44,19,15,118,93,69,65,68;17/59,89,14,49,39,84,74,54,34/61/63;17/50/61/63/92;61/63,20,16,23,8,28,3,73,53/104,112,90,85,78,77,44,43,12,87,75,41,26,81,31,17,2,7,6,84,9,124,109;61,71,51/63/108,23,7,5,3,90,85,27,26,17,16,8,2,87,80,78,55,28,12,116,113,112,106,105,103;46,96,48,45,21/53/61/63/78,51,1,77,76;61,51/63/71,56;22/61/63/119,51,26,106,101,35,30,21,20,8,1,120,116,107,102,89,65,49,40,39,16,15,14,117,115,114,104,44,19;61/63/82,80,78,55,53,28,27,49,41,37,26,23,7,5,3,90,85,77,76,31,20,8,6,112,81,75,12,97,87;42/61,78,77,76,26,71,51/63/102;32/61/63/65/70;61/63,23,13,28,3,73,53/66,68,65;50/61/63/122/123;58,59,55,53/61/63,73;17,7,2/47/61,66,51/63/84;31/38,13/61/63,113/107;5/61/63/95,78,77,113,110,76,26,111,101,122,121,120,85,80,70;61/63/70/78,80,5,49,43,35,30,51,27,25,1,77,76,53,28/88,94,79,89,39,114,10;19/50/61/63/86,51,1,77,76,80,78,55,53,35,30,28,27,84,43,25,9,49,34,89,39,110,14;33/61/63;36/61/63"

theorem safe6_24_60_0 : Book [62,64,72,57,67] [60,24,0,91,83,100,52] cells6_24_60_0 :=
  computed (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_60_0) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_60_1) (TriGrid.leaf Cube5.FamilyLate.T6_24_60_2))) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_60_3) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_60_4) (TriGrid.leaf Cube5.FamilyLate.T6_24_60_5)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_60_6) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_60_7) (TriGrid.leaf Cube5.FamilyLate.T6_24_60_8))) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_60_9) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_60_10) (TriGrid.leaf Cube5.FamilyLate.T6_24_60_11))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_60_12) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_60_13) (TriGrid.leaf Cube5.FamilyLate.T6_24_60_14))) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_60_15) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_60_16) (TriGrid.leaf Cube5.FamilyLate.T6_24_60_17)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_60_18) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_60_19) (TriGrid.leaf Cube5.FamilyLate.T6_24_60_20))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_24_60_21) (TriGrid.leaf Cube5.FamilyLate.T6_24_60_22)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T6_special15) (TriGrid.leaf Cube5.FamilyLate.T6_special16)))))) (by decide +kernel)

end Cube5.TriGrid

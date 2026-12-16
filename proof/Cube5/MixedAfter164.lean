import Cube5.MixedLateS_7
import Cube5.MixedLateT19_41_67
import Cube5.MixedLateT19_43_67
import Cube5.MixedLateT4_24_104
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def afterBits164 : Nat := gridNum% "46/81,42,32,60,45,38,37,35,25,85,75,36,30,11,5,96,86,80/83,112,106,118,18,69,68,70,65,56,55,22,6,2,57,7,82/104,12,10,8,14,9,84,24;4/24/104;19/41/67;19/43/67"
theorem afterSafe164 : Book [91,124,93] [20,33,31,0,62] afterBits164 :=
  computed (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedS_141) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedT4_24_104)) (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedT19_41_67) (TriGrid.leaf Cube5.FamilyLate.MixedLate.orderedT19_43_67))) (by decide +kernel)

end Cube5.Mixed

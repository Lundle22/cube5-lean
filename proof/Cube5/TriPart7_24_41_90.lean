import Cube5.TriBook
import Cube5.TriNumeral
import Cube5.FamilyLate7Special
import Cube5.FamilyLate7_90

namespace Cube5.TriGrid
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def cells7_24_41_90 : Nat := gridNum% "10/66/68,61,60,73,63/69,17,15,119,19;54/66/70"

theorem safe7_24_41_90 : Book [62,64,72,52,67] [41,24,0,91,83,100,57] cells7_24_41_90 :=
  computed (TriGrid.join (TriGrid.leaf Cube5.FamilyLate.T7_24_41_2250) (TriGrid.leaf Cube5.FamilyLate.T7_special)) (by decide +kernel)

end Cube5.TriGrid

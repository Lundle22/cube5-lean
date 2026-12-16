import Cube5.TriBook
import Cube5.TriNumeral
import Cube5.FamilyLate6Special17

namespace Cube5.TriGrid
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def cells6_24_60_1 : Nat := gridNum% "61/63/98"

theorem safe6_24_60_1 : Book [62,64,72,57,67] [60,24,0,91,83,100,52] cells6_24_60_1 :=
  computed (TriGrid.leaf Cube5.FamilyLate.T6_special17) (by decide +kernel)

end Cube5.TriGrid

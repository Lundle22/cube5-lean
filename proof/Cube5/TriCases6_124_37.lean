import Cube5.TriPart6_124_37_0
import Cube5.TriPart6_124_37_1

namespace Cube5.TriGrid
open Packed
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def bits6_124_37 : Nat := (cells6_124_37_0 ||| cells6_124_37_1)
theorem set6_124_37 : Book [62,64,72,57,67] [37,124,0,91,83,100,52] bits6_124_37 :=
  (TriGrid.join safe6_124_37_0 safe6_124_37_1)

theorem zone6_124_37_0 : Middle [62,64,72,57,67] [124,0,91,83,100,52] (raster (lineMask [41]) [24]) :=
  group 37 [24] [41] [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50,51,53,54,55,56,58,59,60,61,63,65,66,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,86,87,88,89,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123] set6_124_37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Cube5.TriGrid

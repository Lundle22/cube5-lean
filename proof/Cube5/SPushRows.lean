import Cube5.SPushGroup
import Cube5.SPushSet
import Cube5.SPushDSet

namespace Cube5.SPush.Rows
open Packed
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

private theorem branch0_0 : Branches [1,46,57,93] marks (lineMask [2,25,27,29,32,36,37,38,42,43,44,47,50,55,56,58,65,66,69,77,86,92,97,111,113,114,122]) :=
  checkedGroup Pack000.held8 [1,46,57,93] [2,25,27,29,32,36,37,38,42,43,44,47,50,55,56,58,65,66,69,77,86,92,97,111,113,114,122] ((CubeMove.layers.symmetry.comp (CubeMove.inner.symmetry.comp CubeMove.layers.symmetry)).comp CubeMove.swapYZ.symmetry) [121,6,37,93] [122,109,107,105,32,56,57,58,82,83,80,7,114,39,36,38,89,86,85,117,66,92,17,51,53,50,2] (by decide +kernel)

private theorem branch0_1 : Branches [1,46,57,93] marks (lineMask [4,9,17,21,22,24,30,45,48,49,59,68,72,90,94,96,107,109,117]) :=
  checkedGroup DPack002.held13 [1,46,57,93] [4,9,17,21,22,24,30,45,48,49,59,68,72,90,94,96,107,109,117] CubeMove.swapYZ.symmetry [1,106,37,93] [4,29,77,101,102,104,30,105,108,109,39,88,112,90,94,116,47,49,97] (by decide +kernel)

private theorem branch0_2 : Branches [1,46,57,93] marks (lineMask [7,10,12,14,35,39,51,53,71,73,74,82,85]) :=
  checkedGroup Pack000.held9 [1,46,57,93] [7,10,12,14,35,39,51,53,71,73,74,82,85] (CubeMove.swapXY.symmetry.comp CubeMove.swapYZ.symmetry) [5,106,37,93] [35,50,60,70,51,71,7,17,107,117,122,38,53] (by decide +kernel)

private theorem branch0_3 : Branches [1,46,57,93] marks (lineMask [26,60,83,105,106,108,110,112,120,121]) :=
  checkedGroup DPack002.held23 [1,46,57,93] [26,60,83,105,106,108,110,112,120,121] LineAutomorphism.identity [1,46,57,93] [26,60,83,105,106,108,110,112,120,121] (by decide +kernel)

private theorem branch0_4 : Branches [1,46,57,93] marks (lineMask [11,13,16,34,61,91,95,99]) :=
  checkedGroup Pack001.held8 [1,46,57,93] [11,13,16,34,61,91,95,99] ((CubeMove.layers.symmetry.comp (CubeMove.inner.symmetry.comp CubeMove.layers.symmetry)).comp (CubeMove.swapXY.symmetry.comp (CubeMove.swapYZ.symmetry.comp CubeMove.swapXY.symmetry))) [49,26,57,93] [39,89,44,6,37,43,103,3] (by decide +kernel)

private theorem branch0_5 : Branches [1,46,57,93] marks (lineMask [5,6,64,87,88,89]) :=
  checkedGroup DPack004.held9 [1,46,57,93] [5,6,64,87,88,89] CubeMove.swapXY.symmetry [5,34,61,93] [1,6,72,87,92,97] (by decide +kernel)

private theorem branch0_6 : Branches [1,46,57,93] marks (lineMask [3,20,23,70,100,123]) :=
  checkedGroup Pack010.held7 [1,46,57,93] [3,20,23,70,100,123] ((CubeMove.layers.symmetry.comp (CubeMove.inner.symmetry.comp CubeMove.layers.symmetry)).comp LineAutomorphism.identity) [121,26,57,93] [123,104,103,54,24,3] (by decide +kernel)

private theorem branch0_7 : Branches [1,46,57,93] marks (lineMask [15,40,75,115,118]) :=
  checkedGroup Pack017.held1 [1,46,57,93] [15,40,75,115,118] (CubeMove.swapXY.symmetry.comp CubeMove.swapYZ.symmetry) [5,106,37,93] [75,76,3,79,94] (by decide +kernel)

private theorem branch0_8 : Branches [1,46,57,93] marks (lineMask [8,33,101,116]) :=
  checkedGroup Pack012.held4 [1,46,57,93] [8,33,101,116] ((CubeMove.layers.symmetry.comp (CubeMove.inner.symmetry.comp CubeMove.layers.symmetry)).comp (CubeMove.swapXY.symmetry.comp (CubeMove.swapYZ.symmetry.comp CubeMove.swapXY.symmetry))) [49,26,57,93] [84,81,45,40] (by decide +kernel)

private theorem branch0_9 : Branches [1,46,57,93] marks (lineMask [78,79,98]) :=
  checkedGroup DPack004.held4 [1,46,57,93] [78,79,98] CubeMove.swapXY.symmetry [5,34,61,93] [90,95,94] (by decide +kernel)

private theorem branch0_10 : Branches [1,46,57,93] marks (lineMask [63,76,102]) :=
  checkedGroup DPack004.held14 [1,46,57,93] [63,76,102] ((CubeMove.layers.symmetry.comp (CubeMove.inner.symmetry.comp CubeMove.layers.symmetry)).comp (CubeMove.swapYZ.symmetry.comp CubeMove.swapXY.symmetry)) [49,30,61,93] [87,44,54] (by decide +kernel)

private theorem branch0_11 : Branches [1,46,57,93] marks (lineMask [67,80,84]) :=
  checkedGroup DPack002.held27 [1,46,57,93] [67,80,84] (CubeMove.swapXY.symmetry.comp (CubeMove.swapYZ.symmetry.comp CubeMove.swapXY.symmetry)) [25,46,57,93] [67,8,108] (by decide +kernel)

private theorem branch0_12 : Branches [1,46,57,93] marks (lineMask [54,104]) :=
  checkedGroup Pack014.held6 [1,46,57,93] [54,104] (CubeMove.swapXY.symmetry.comp CubeMove.swapYZ.symmetry) [5,106,37,93] [22,24] (by decide +kernel)

private theorem branch0_13 : Branches [1,46,57,93] marks (lineMask [18,41]) :=
  checkedGroup DPack005.held24 [1,46,57,93] [18,41] LineAutomorphism.identity [1,46,57,93] [18,41] (by decide +kernel)

private theorem branch0_14 : Branches [1,46,57,93] marks (lineMask [28,119]) :=
  checkedGroup Pack012.held3 [1,46,57,93] [28,119] ((CubeMove.layers.symmetry.comp (CubeMove.inner.symmetry.comp CubeMove.layers.symmetry)).comp CubeMove.swapXY.symmetry) [109,30,61,93] [44,3] (by decide +kernel)

private theorem branch0_15 : Branches [1,46,57,93] marks (lineMask [81]) :=
  checkedGroup Pack017.held0 [1,46,57,93] [81] CubeMove.swapXY.symmetry [5,34,61,93] [81] (by decide +kernel)

private theorem branch0_16 : Branches [1,46,57,93] marks (lineMask [19]) :=
  checkedGroup DPack004.held24 [1,46,57,93] [19] (CubeMove.swapXY.symmetry.comp (CubeMove.swapYZ.symmetry.comp CubeMove.swapXY.symmetry)) [25,46,57,93] [115] (by decide +kernel)

private theorem branch0_17 : Branches [1,46,57,93] marks (lineMask [103]) :=
  checkedGroup Pack018.held0 [1,46,57,93] [103] (CubeMove.swapXY.symmetry.comp CubeMove.swapYZ.symmetry) [5,106,37,93] [19] (by decide +kernel)

private theorem branch0_18 : Branches [1,46,57,93] marks (lineMask [52]) :=
  checkedGroup DPack000.held7 [1,46,57,93] [52] ((CubeMove.layers.symmetry.comp (CubeMove.inner.symmetry.comp CubeMove.layers.symmetry)).comp LineAutomorphism.identity) [121,26,57,93] [72] (by decide +kernel)

theorem safe0 : Safe (On [1,46,57,93]) (On marks) := by
  apply finish (merge (merge (merge (merge branch0_0 branch0_1) (merge branch0_2 branch0_3)) (merge (merge branch0_4 branch0_5) (merge branch0_6 (merge branch0_7 branch0_8)))) (merge (merge (merge branch0_9 branch0_10) (merge branch0_11 (merge branch0_12 branch0_13))) (merge (merge branch0_14 branch0_15) (merge branch0_16 (merge branch0_17 branch0_18)))))
  · decide +kernel
  · exact ⟨2, by decide +kernel, by unfold Bit; decide +kernel⟩

end Cube5.SPush.Rows
#print axioms Cube5.SPush.Rows.safe0

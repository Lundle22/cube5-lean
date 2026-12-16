import Cube5.FamilySideAnchorE017
import Cube5.FamilySideAnchorE018
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def extraBits49 : Nat := gridNum% "38,28,29,54,50,2,52,27,47,37,36/56,14,10,12,22,5,6,32,7,57,58/91;38,36,37/17/91;19/36,2,22,7,57,32,47,37,38/59,69,74/72,83,88,29,54,3,53,27,102,78,79,77,92,97,122;3/79,27,102,76,77/10/112,2,22,17,117,37,42,7,32,107,122/113,38,88;3/76/110,25,30,10,35/65,92,117,66,67/122,17,22,7,107,32,37,2,27,102,112;36/5,14,10,12,16,8,9/38,37,35/50/91,122,107,117,17,92,90;2/36,38,37/9/45,105,100,110,10,27,26,35,25/57,30,5,55,56;36,88,13,38,37/12,14,10/58,56,57/19,77,97,92,90,91,115;2/57,58,56/109,105,108/66/36,14,10,88,13,38,37/6;3/99/38,36,35/49/22,26,25,27,37,56,59,9,5,57,32,7,2;29/84,56,55,115,19,91,90,6,5,57,7,77,92,82,81/102,108,109,36,39,32,37,47,97,122,107;16/9/36,38,35/95,59,56,25,26,48,49,27,37,32,57,22,47,107,122,17,117,92,90,91,79;40/29/56,55,58/5,84,81,36,39,77,82,32,37,47,97,122,102,109,108,107,57,7,6;2/35/38,36,37/49/84,82,80/26,25,27;6,17,2,7,5/56,58,57/10/70,23,22,20,45;2,6,5,17,7/10/57,56,55/115,90,92,91,19;108,84,81,77,82,47,97,102,122,107,109/114/7,56,55,5,6,39,36,37,42,57,32;114/17,16,18/58,56,57/115,77,97,92,90,19,91;2/27,32,37,26,25/38,35,36/87,85,86;109,39,36,56,55,37,32,84,81,25,29,77,82,47,97,5,6,7,57,2,27,102,122,107,108/54/19,91,115"
theorem extraSafe49 : Book [124,93] [33,31,0,62] extraBits49 :=
  computed (reorder (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T21) (TriGrid.leaf Cube5.FamilySide.AnchorE017.T22)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T23) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T24) (TriGrid.leaf Cube5.FamilySide.AnchorE017.T25)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T26) (TriGrid.leaf Cube5.FamilySide.AnchorE017.T27)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T28) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T29) (TriGrid.leaf Cube5.FamilySide.AnchorE017.T30))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T31) (TriGrid.leaf Cube5.FamilySide.AnchorE017.T32)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T33) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T34) (TriGrid.leaf Cube5.FamilySide.AnchorE017.T35)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T36) (TriGrid.leaf Cube5.FamilySide.AnchorE017.T37)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T38) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T39) (TriGrid.leaf Cube5.FamilySide.AnchorE018.T0))))))) (by decide +kernel)

end Cube5.Mixed

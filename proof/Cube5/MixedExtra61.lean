import Cube5.FamilySideAnchorE023
import Cube5.FamilySideAnchorE024
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def extraBits61 : Nat := gridNum% "3/26,32,47,37,38,36,86,21,61,1,101/66/72,117,122,57,107,2,7,22,97/84,14,19,54,74,9,59;1/85,25,35,100,60,5,30,80,90,10,110/117,56,66,69,74,22,23,61,21,50,70,55,59,101,104,7,57,102,107/121,32,37,47,97,122,123;59,10,110,25,35,5,30,50,70,69,74,55,58/19,1,6,16,17/123,32,57,27,37,107,117,47,97,121,122;1/106/45,8,9,7,57,2,52,27,32,13,113,37,38,10,110,25,35,70,95/99,24,49;8,5,6/25/44/50;79/84/14,25,35,50,70,97,122,73,74,66,71,5,30,55,56,57,107,86,111,102,117,32,47,110,112,36,37,39,114;4,29,54,25,26,28,76/5/6/121,122,123;70/97,2,17,22,72/106/107,102,122,7,57;8,36,86,117,122,2,22,57,107,1,11,6,7/9,29,39,34,84/63,10,110,72,97,5,55,25,30,32,47,35,37,13,38;1/47,32,57,107,117,102,103,21,101,61,86,5,55,25,30,10,110,35,36,27,37/48,73,123/97/114;5/19/60/79,1,76,25,26,29,54/123,121,122;46/47,10,110,102,112,25,35,5,30,55,56,57,107,32,37/74,72,96,70,73,24,99;29,25,26/46/79/110/117,2,102,27,37,56,58,32,57,107,112;9,61,21,26,101,1,16,5,6,29,79,4,14/60/19/121,122,123;2/4,1,16,5,6,9,14/28/123,100,102,18,43,101,21,65,68,61,66,50,60,55,56,7,57,32,37,47,97,121,122;25/100,101,103/15,16,17/90/70/72,77,97,57,82,52,102,27,32,22,47;5/15/22,49,99,20,24/25/83;8,70,95,111,113,110,115,25,45,30,105,2,102,27,37,32,57,5,7/50/84;10/25/36,2,22,7,57,72,97,32,47,21,41,101,116,37,38,61,111/70/104,14,39,109,114;19/37,92,97,57,82,107,117,72,122,32,47,38,39/66/84,109,114,44,104,9,59"
theorem extraSafe61 : Book [124,93] [33,31,0,62] extraBits61 :=
  computed (reorder (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE023.T21) (TriGrid.leaf Cube5.FamilySide.AnchorE023.T22)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE023.T23) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE023.T24) (TriGrid.leaf Cube5.FamilySide.AnchorE023.T25)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE023.T26) (TriGrid.leaf Cube5.FamilySide.AnchorE023.T27)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE023.T28) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE023.T29) (TriGrid.leaf Cube5.FamilySide.AnchorE023.T30))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE023.T31) (TriGrid.leaf Cube5.FamilySide.AnchorE023.T32)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE023.T33) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE023.T34) (TriGrid.leaf Cube5.FamilySide.AnchorE023.T35)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE023.T36) (TriGrid.leaf Cube5.FamilySide.AnchorE023.T37)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE023.T38) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE023.T39) (TriGrid.leaf Cube5.FamilySide.AnchorE024.T0))))))) (by decide +kernel)

end Cube5.Mixed

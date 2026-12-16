import Cube5.FamilySideAnchorG000
import Cube5.FamilySideAnchorG001
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def extraBits99 : Nat := gridNum% "102,29,54,4,76,50,53,2,52/103,109,119,25,26,100,104,8,13,3,28/65,18,43,66,68,56,58,55,60;11/13/16,92,117,17,19,1,6/39,89,114/107,73,74,66,71,112,122,56,58,2,22,7,57;13/30,85,90,73,74,70,95,10,110,35,45/49,24,99/112,102,122;6,14,19,5,9,1,11/41,61,101,7,107,27,102,32,37,2,22,17,92,40,42/51,57,58,73,74,56,71,28,29,26,76;25/75,36,38,37,47,45,70,32,57,102,117,85,86,80,82,72,122,92,97,81,87,90,95/79,29,54/43,18,118;43,18,68/54/66/84,89,94;7,10,14,2,12,77,92,56,58,57,82,8,9/27,25,26,50,54,52,102,36,38,32,37/44;27,50,54,2,52,17,92,36,38,37,42,28,29/7,5,6,10,14,12,22,56,58,32,57/84;9,6,8/14,50,54,36,38,25,29,52,77,27,37,32,57,2,7,10,12/84,56,58,34,59;29,26,28/54,10,14,56,58,5,9,12,17,7,57,32,37,2,27,50,52/44,36,38,34,39;19/36,37,38/58,56,57/100,101,102;37,36,38/75,76,77/99;14/34,56,57,59,84/49,45,48;58,56,57/73,120,121,48,123/75,82,97,77,79/90;12,5,9,10,14,4,8/38,36,37/45/74/99,85,86,75,87;16,10,14,6,9,8,12/23,111,112,36,37,38,113,3,13/50/73,48,98;12,6,9,10,14,8,16/50/83,78,98/123,120,121,48,73;3,56,57,26,29,58,63,50,54,52,76,28,53/10/13,36,37,38,113/120,121,123;16,1,6/27,58,59,36,38,57,82,2,102,25,29,32,37/44,28,100,17,42,50,52,54,74,90,92,69,94;9,36,38,39,114,14,24/28,4,100,25,26/29/48"
theorem extraSafe99 : Book [124,93] [33,31,0,62] extraBits99 :=
  computed (reorder (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG000.T28) (TriGrid.leaf Cube5.FamilySide.AnchorG000.T29)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG000.T30) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG000.T31) (TriGrid.leaf Cube5.FamilySide.AnchorG000.T32)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG000.T33) (TriGrid.leaf Cube5.FamilySide.AnchorG000.T34)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG000.T35) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG000.T36) (TriGrid.leaf Cube5.FamilySide.AnchorG000.T37))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG000.T38) (TriGrid.leaf Cube5.FamilySide.AnchorG000.T39)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG001.T0) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG001.T1) (TriGrid.leaf Cube5.FamilySide.AnchorG001.T2)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG001.T3) (TriGrid.leaf Cube5.FamilySide.AnchorG001.T4)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG001.T5) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG001.T6) (TriGrid.leaf Cube5.FamilySide.AnchorG001.T7))))))) (by decide +kernel)

end Cube5.Mixed

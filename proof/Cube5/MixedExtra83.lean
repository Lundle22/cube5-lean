import Cube5.FamilySideAnchorF010
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def extraBits83 : Nat := gridNum% "104,109,119/5/110/112,56,58,7,57,107,117/92,2,12,32,37,17,42;17/48,86,89,72,96,10,85,25,35,45,46/115,5,30,105,110;3/24,36,111,85,86,5,9,7,57,25,26,2,102,27,32,110,114,10,60,35,37,38,113,78,88,63,83,49,99,22,23/120,105,115;75/5/83,78,98/112,56,58,2,12,7,57,17,92,107,117/115,32,37,40,42,15,41,66,67,105,110,65,90;3/75,26,29,5,55,25,30,45,70,90,95/89,38,39,10,35,64,114,85,86;6/43,10,13,9,14,16,19,18,68,40,41/99/110/117,17,92,102,112;25/79/119,55,56,70,74,50,60,65,66,18,68,58,73,63,43,102,103,104,109/120,45,95;122/13,10,14/91;99/6,8,9/91;45/26,29,28/91;73/6,8,9/14,36,38,32,37,117,122,28,25,58,56,54,50,27,52,57,107,2,7,12,10/91;28,26,29/111/91;113/19/91;83/38,36,37/91;108,56,58,38,36,8,20,6,5,7,57,32,37,10,14,22,12,42,17,117,119,116,120/49/91;26,28,29/115/91;6,4,14,5,9/30,2,22,7,57,32,47,37,38,36,86,111,114,50,70,65,90,110,115,55,105/72,83,88,3,53,78,79,77,92,97,122;38,2,22,7,57,1,16,32,47,11,86,36,37/66,56,71/72,3,53,29,54,27,102,83,88,78,79,77,92,97,122;3/51/114,2,22,7,57,32,47,37,38,65,90,50,70,30,55,36,86,105,115,110,111/122,83,88,78,79,77,92,72,97;32,109,108,55,56,107,57/2/76,50,54,29,25,53,3,28,52/37,10,14,13,88,38,36/6"
theorem extraSafe83 : Book [124,93] [33,31,0,62] extraBits83 :=
  computed (reorder (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF010.T3) (TriGrid.leaf Cube5.FamilySide.AnchorF010.T4)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF010.T5) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF010.T6) (TriGrid.leaf Cube5.FamilySide.AnchorF010.T7)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF010.T8) (TriGrid.leaf Cube5.FamilySide.AnchorF010.T9)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF010.T10) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF010.T11) (TriGrid.leaf Cube5.FamilySide.AnchorF010.T12))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF010.T13) (TriGrid.leaf Cube5.FamilySide.AnchorF010.T14)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF010.T15) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF010.T16) (TriGrid.leaf Cube5.FamilySide.AnchorF010.T17)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF010.T18) (TriGrid.leaf Cube5.FamilySide.AnchorF010.T19)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF010.T20) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF010.T21) (TriGrid.leaf Cube5.FamilySide.AnchorF010.T22))))))) (by decide +kernel)

end Cube5.Mixed

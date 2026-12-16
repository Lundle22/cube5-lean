import Cube5.FamilySideAnchorC005
import Cube5.FamilySideAnchorD000
import Cube5.FamilySideAnchorE000
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def extraBits13 : Nat := gridNum% "1/19/44,117,122,57,107,22,72,32,47,37,38,29,39,94,119;10/19/20,36,38,27,37,32,57,2,7,49,99,22,24/25/90/92/102,52,77;3/47,2,77,7,57,27,32,72,122/70,8,9,5,30,50,55/112,105,106,108,116;76,1,26/5/118,12,22,108,123,17,92,105,110,115,117/73,37,42,7,32,57,58,50,54,51,56,71,74;4,9,19,29,54/15,1,6,16,17/65,2,102,27,47,37,38,10,14,11,36,111,114,105,110,90,115/122,72,97;5/7,32,37,27,102,2,17,1,76,51,66,112,117,56,58,57,107/53,3,103/110,48,72,96,97,90,95,10,85;30,25,35,110,115,5,105/109,97,122,22,23,100,102,101,21,61,66,50,70,14,19,55,56,9,59/99,84,94;19,22,23,8,20,5,6,4,9/25/60,117,122,57,107,2,7,12,14,10,110/119,51,53,29,54,104,114;1/10/54/94/107,22,72,117,122,92,97,57,82;1/47,29,44,117,122,57,107,38,39,32,37/70,5,30,50,55/92,78,79,2,7,22,72,77,97;1/53,9,84,32,107,57,59,58,63/86/44/97,2,102,112,117,27,37,47,122;1/9/84,32,107,53,63,57,58,64,94,34,59/86/112,97,122,37,47,2,27,102,117;1/2/83,36,111,86,89,78,88/72,25,30,32,107,57,58,56,71,102,112,101,61,21,46,17,117,37,42,45,47,48,96;1/4,9,14/70,5,30,50,55/120,65,90,105,115,121,122,45,95;122,123,121/14,36,38,29,25,56,58,27,37,32,57,8,6,50,54,102,52,2,7,12,10/91;8,5,6/12,58,56,36,38,57,32,17,117,42,37,28,29,54,50,27,52,2,7,10,14/91;12,10,14/111,38,37,50,52,28,29,51,26,9,5,6,1,11,36/91;36,25,26,56,58,57,107,27,32,37,38/14,50,54,102,52,8,9,2,7,12,10/91;6,5,9/92,90,94/91;16,27,47,10,14,37,38,113,114,36,111,1,11/25/77,22,122,52,102,92,97/99,32,57,80,82,61,81,4,9,20,21,24,49"
theorem extraSafe13 : Book [124,93] [33,31,0,62] extraBits13 :=
  computed (reorder (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorC005.T20) (TriGrid.leaf Cube5.FamilySide.AnchorC005.T21)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorC005.T22) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorC005.T23) (TriGrid.leaf Cube5.FamilySide.AnchorC005.T24)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorC005.T25) (TriGrid.leaf Cube5.FamilySide.AnchorC005.T26)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorC005.T27) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorC005.T28) (TriGrid.leaf Cube5.FamilySide.AnchorC005.T29))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorC005.T30) (TriGrid.leaf Cube5.FamilySide.AnchorC005.T31)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorC005.T32) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorC005.T33) (TriGrid.leaf Cube5.FamilySide.AnchorD000.T0)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorD000.T1) (TriGrid.leaf Cube5.FamilySide.AnchorD000.T2)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorD000.T3) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorD000.T4) (TriGrid.leaf Cube5.FamilySide.AnchorE000.T0))))))) (by decide +kernel)

end Cube5.Mixed

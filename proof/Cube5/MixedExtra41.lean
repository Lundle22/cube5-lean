import Cube5.FamilySideAnchorE013
import Cube5.FamilySideAnchorE014
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def extraBits41 : Nat := gridNum% "3/19/38,13,113/96,25,30,45,46,48,72;10,112,117,2,102,97,122,37,47,26,27,25,30,35,110,11,13/63/99,49,74;8,49,99,20,24,2,22,37,42,32,57,12,16,5,7/39,35,60,1,6,85,86,10,11,14,89,36,38/100,105,115,106,112;5/46,32,37,47,49/90/97,51,66,56,58,7,57,107,112,22,122/110/117,50,54,52,102,2,12,17,92;3/10/50/70/84,11,86,2,102,27,47,36,37,29,39,9,34/90/97,22,72;16/29,1,51,25,26/50/67/70/72,36,38,92,97,57,82,32,37,22,47;50/79,29,54/106,11,86,10,14,2,12,22,72,36,38,37,47,102,122,32,57,107,109/67/90/70;79/112,37,47,2,27,102,117/46,72,96,25,30,45,48;25/47,36,38,27,37,72,97/70/87,85,86,2,52,77,92/99,24,49;5,6,8/9/91;26,29,25/107,10,14,54,50,9,8,7,12,2,52,36,38,27,37,58,56,32,57,106,109/91;117/54,6,5,58,56,7,57,29,28,38,36,10,14,12,17,37,32,27,2,52,50/91;10,14,12/22,36,38,56,58,57,32,29,28,54,50,47,37,27,52,6,5,2,7/91;96,82,77,97,99/37,36,38/91;3/19,7,22,16,17/50/72,2,102,77,97,57,82,27,32,47,122/73,58,68;2/37,38,36/49,45,48/86/56,54,50,68,53,58,57/26;48,59,56,57,32,107,117,122,22,47,49/41,36,35,91,90,25,26,37,27,17,92,42,44/74;108,39,36,37,32,47,97,122,102,107,109/81,56,55,91,90,5,6,57,7,77,92,82,84/114;2/36,35,37/74/85,86,89/91,92,90;76,117,42,27,32,5,6,91,90,77,92,47,97,29,25,50,54,58,56,7,57,122,107,102,2,52,28/109,108,105/114"
theorem extraSafe41 : Book [124,93] [33,31,0,62] extraBits41 :=
  computed (reorder (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE013.T21) (TriGrid.leaf Cube5.FamilySide.AnchorE013.T22)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE013.T23) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE013.T24) (TriGrid.leaf Cube5.FamilySide.AnchorE013.T25)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE013.T26) (TriGrid.leaf Cube5.FamilySide.AnchorE013.T27)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE013.T28) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE013.T29) (TriGrid.leaf Cube5.FamilySide.AnchorE013.T30))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE013.T31) (TriGrid.leaf Cube5.FamilySide.AnchorE013.T32)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE013.T33) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE013.T34) (TriGrid.leaf Cube5.FamilySide.AnchorE013.T35)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE013.T36) (TriGrid.leaf Cube5.FamilySide.AnchorE013.T37)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE013.T38) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE013.T39) (TriGrid.leaf Cube5.FamilySide.AnchorE014.T0))))))) (by decide +kernel)

end Cube5.Mixed

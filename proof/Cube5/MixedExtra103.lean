import Cube5.FamilySideAnchorG002
import Cube5.FamilySideAnchorG003
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def extraBits103 : Nat := gridNum% "67,28,100,2,52,32,82,36,38,50,54,51,56,57,58,59,74,25,29,27,37,66,69,17,42/90,92,94/114;90/91,25,29,28,100,36,38,2,52,27,37,32,82,57,58,59,74,50,54,51,56,1,6,68,69,16,66,92,94/114;77,56,58,5,6,7,57,36,38,32,37,2,27/34/19,10,14,8,20,12,22,42,117,15,17;29/45/59,36,38,37,47,32,82,57,58;104,108,116,109,114/5,2,22,10,14,12,20,8,9/94,90,92/49;34/58,5,6,36,38,8,20,10,14,2,77,12,22,27,37,7,32,56,57/119;34/90,18,68,79,95,19,43,91,92/99,96,97;4,51,56,70,71,39,114,49,74,25,26,28,100,14,24/9,50,54,2,52,36,38,27,37,32,82,57,58,59,109/121;28,8,20,56,58,10,14,5,9,2,12,7,57,32,42,26,27/49/72;28,25,26/9/72/120,121,123;83,56,58,5,9,2,22,7,57,32,42,37,38,10,14,11,36,86,89,78,88/45/74/99;48/105/119,90,92,1,6,16,91,15,41;81,56,58,5,9,7,57,32,42,8,20,2,22,10,12,37,38,11,36,75,99,1,26,76,86/90,91,92/123;67,32,82,28,100,50,52,54,59,57,58,51,56,66,69/90,36,38,25,29,2,102,27,37,17,42,92,94/123;87,32,42,8,20,10,12,14,39,37,38,11,36,86,89/90,56,58,5,9,2,22,7,57,77,82,92,94/123;90/94,56,58,5,9,7,57,8,20,32,42,2,22,10,12,37,38,14,39,84,89/123;9,36,38,27,37,25,29,32,82,28,100,2,102,50,52,57,58,54,74,59,109/21,20,22/68;28,56,58,7,57,32,42,26,27/108,109,114,104,116/20,37,38,36,86,10,11,5,9,2,22,8,12/49;24,48,96,49,74/69/109/112;2/24,58,59,50,54,51,56,70,71,49,74/25/26/112/121"
theorem extraSafe103 : Book [124,93] [33,31,0,62] extraBits103 :=
  computed (reorder (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T28) (TriGrid.leaf Cube5.FamilySide.AnchorG002.T29)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T30) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T31) (TriGrid.leaf Cube5.FamilySide.AnchorG002.T32)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T33) (TriGrid.leaf Cube5.FamilySide.AnchorG002.T34)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T35) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T36) (TriGrid.leaf Cube5.FamilySide.AnchorG002.T37))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T38) (TriGrid.leaf Cube5.FamilySide.AnchorG002.T39)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG003.T0) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG003.T1) (TriGrid.leaf Cube5.FamilySide.AnchorG003.T2)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG003.T3) (TriGrid.leaf Cube5.FamilySide.AnchorG003.T4)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG003.T5) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG003.T6) (TriGrid.leaf Cube5.FamilySide.AnchorG003.T7))))))) (by decide +kernel)

end Cube5.Mixed

import Cube5.FamilySideAnchorG004
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def extraBits106 : Nat := gridNum% "2/5/10/13/20/73,71,74;35,110,115,5,105,25,30/87,27,37,47,122,86,89,92,97/119;25/90/103/105,30,55/119,104,109;77,36,38,82,97,37,47,25,29,2,27/79,54,104/43,32,57,22,72,107,122,116,117,18,118/90/70;3/16,1,11/46/73,112,117,10,110,2,17,25,35,5,30,7,107,56,57,50,55,70,74;8,6,9,3,13/19,10,110,25,35,73,74,50,70,5,30,55,56,112,117,57,107,2,7,17,18/46;76,109,119,57,82,100,104,32,37,50,51,2,102,25,27,1,26,28,52/69,55,60,56,58,65,66,54,59/45,46,72,20,95;75,76,77/5/66,2,12,105,110,17,92,90,115,65,67/119,104,109,56,58,7,57,32,37,40,42,15,41;105,106,112,100,115/116,101,111/119;5/14,10,11/50/76/114/120,45,70,121,122;41,36,86,21,61/57,117,122,6,8,2,22,7,107/63,72,97,32,47,37,39,13,38;25/90/95,45,70/116,10,14,11,86,111,121/123,2,52,102,117,120,122;5/90/115,105,110/96,50,54,51,66,71,121/123,2,12,22,97,120,122"
theorem extraSafe106 : Book [124,93] [33,31,0,62] extraBits106 :=
  computed (reorder (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG004.T8) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG004.T9) (TriGrid.leaf Cube5.FamilySide.AnchorG004.T10))) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG004.T11) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG004.T12) (TriGrid.leaf Cube5.FamilySide.AnchorG004.T13)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG004.T14) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG004.T15) (TriGrid.leaf Cube5.FamilySide.AnchorG004.T16))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG004.T17) (TriGrid.leaf Cube5.FamilySide.AnchorG004.T18)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG004.T19) (TriGrid.leaf Cube5.FamilySide.AnchorG004.T20)))))) (by decide +kernel)

end Cube5.Mixed

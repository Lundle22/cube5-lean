import Cube5.FamilySideAnchorG002
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def extraBits102 : Nat := gridNum% "104/57,50,54,36,38,32,37,28,29,110,111,10,14,27,52,2,12,5,6,112,122,7,107,56,58/89;18/37,36,38/98,48,73/114/121,120,123;15/37,36,38/49;2/26/34,56,57,59,84/37,36,38/49,45,48;2/26/37,36,38/48,45,49/71,21,96;3/10/50/63,111,112,36,37,38,113/73,56,57,53,58;3/50/10/63,71,72,56,57,58,73/113,36,37,13,38;37,36,38/68,116,117,18,118/81,80,85,75,99;57,56,58/88,96,97,78,98/41,40,65,15,119;37,36,38/68,116,117,18,118/87,76,96,85,86;29,25,26/74/84;36,37,38/96,85,87,76,86/119,116,117,15,41;52,25,29,50,54,4,28/58,56,57/105/114/119,65,66,15,67;1/3,25,29,28,53/44,14,114,36,37,39,49/120,121,123;1/3,5,9,8,13/84,54,74,56,57,59,109/120,121,123;3/29,25,26/66/91,5,9,56,58,17,22,2,27,102,107,43,44,36,38,7,57,32,37,42,117,90,92,79,95;3/51,5,9,37,38,10,14,36,111,6,11,25,29,1,26/57,56,58/91,90,92,79,95/22;18,25,29,57,58,50,54,56,71,26,51,5,9,1,6,10,11,3,13/37,36,38/91,19,115,90,92/102;7,75,79,77,97,56,58,57,82,2,17/27,36,38,25,26,50,54,28,100,52,102,32,37/34;41,28,100,2,52,25,29,36,38,27,37,32,82,57,58,1,6,59,74,50,54,51,56,16,66,15,119/90,91,92/114"
theorem extraSafe102 : Book [124,93] [33,31,0,62] extraBits102 :=
  computed (reorder (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T8) (TriGrid.leaf Cube5.FamilySide.AnchorG002.T9)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T10) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T11) (TriGrid.leaf Cube5.FamilySide.AnchorG002.T12)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T13) (TriGrid.leaf Cube5.FamilySide.AnchorG002.T14)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T15) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T16) (TriGrid.leaf Cube5.FamilySide.AnchorG002.T17))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T18) (TriGrid.leaf Cube5.FamilySide.AnchorG002.T19)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T20) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T21) (TriGrid.leaf Cube5.FamilySide.AnchorG002.T22)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T23) (TriGrid.leaf Cube5.FamilySide.AnchorG002.T24)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T25) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG002.T26) (TriGrid.leaf Cube5.FamilySide.AnchorG002.T27))))))) (by decide +kernel)

end Cube5.Mixed

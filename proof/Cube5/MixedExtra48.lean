import Cube5.FamilySideAnchorE017
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def extraBits48 : Nat := gridNum% "5/87,45,70,90,95,24,49,2,52,85,86,75,99,77,92/119/122;3/96/123,5,55,25,30,45,70,77,92,22,97,120,122,48,73;6,1,16/25/67/99,2,52,10,14,77,92,36,38,27,37,85,87,11,86,32,57,80,82,24,49,45,70,61,101,90,95,75,81;5/119,104,109,37,47,17,92,40,42,15,41/96,7,32,57,58,50,54,1,76,70,73,51,56,101,61,21,71/97,2,12,22,122;43,1,6,16,19,18,68/65,15,90/117,42,47,32,57,22,72,107,122,17,92;27,25,26,10,14,12,17,2,102/47,113,114,105,115,72,97,7,57,60,110,35,36,32,37/123;3/9/97,25,26,35,36,2,102,27,37,47,72/115,10,60,113,114,105,110/123;1/16/25/92,52,102,85,86,77,87/123,45,70,95,97,48,98;36,10,14,12,16,6,8,2,17,7,57,72,97,32,47,37,38/50/75,45,70,90,95/79,29,54/116;112/52,54,50,25,29,28,100/37,38,36/91;72/12,14,10,5,9,8,20/57,58,56/91;6,8,5/119/91;73/12,6,5,122,102,58,56,36,38,37,32,28,29,50,54,27,52,107,57,7,2,10,14/91;38,37,36/22,14,10,50,54,6,5,28,29,58,56,7,57,47,32,52,27,12,2/91;117/16/91;26,25,29/79/91;5,29,26,50,54,52,28,4,14,107,32,7,9/6/114/91;52,54,50,29,26,6,5,14,9,4,28/110,112,114/91;61/92,90,94/57,58,56/91;122,123,121/54,56,58,9,5,36,38,7,57,32,37,28,26,10,14,22,12,2,27,52,50/91"
theorem extraSafe48 : Book [124,93] [33,31,0,62] extraBits48 :=
  computed (reorder (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T1) (TriGrid.leaf Cube5.FamilySide.AnchorE017.T2)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T3) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T4) (TriGrid.leaf Cube5.FamilySide.AnchorE017.T5)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T6) (TriGrid.leaf Cube5.FamilySide.AnchorE017.T7)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T8) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T9) (TriGrid.leaf Cube5.FamilySide.AnchorE017.T10))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T11) (TriGrid.leaf Cube5.FamilySide.AnchorE017.T12)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T13) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T14) (TriGrid.leaf Cube5.FamilySide.AnchorE017.T15)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T16) (TriGrid.leaf Cube5.FamilySide.AnchorE017.T17)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T18) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorE017.T19) (TriGrid.leaf Cube5.FamilySide.AnchorE017.T20))))))) (by decide +kernel)

end Cube5.Mixed

import Cube5.FamilySideAnchorF017
import Cube5.FamilySideAnchorG000
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def extraBits97 : Nat := gridNum% "25/106,32,57,107,109/90/117,11,86,36,38,27,37,47,72,102,122/70/97,10,14,12,22,2,52,77,92;3/79,2,12,27,37,7,32,57,58,59,64,25,26,29,54/14/98,78,83,95,97;1/9/13,3,8/80,25,35,85,90,30,105;79/18/23,1,26,51,66,101,61,21,22,3,13/95,30,35,10,110,45,70,85,90/122,112,117;5/108,105,110,115,117,118,123/92,2,52,12,22,27,37,17,42/74,7,32,50,54,57,58,51,56,71,73;4,9,14/16/100,101,102,110,115;10/13/18,3,8/90/121;75/5/105,110,115/10/19,9,14/90;4,1,16,5,6,9,14/25/58,70,74,50,60,55,56,63,73/121,45,95,120,122;23,3,13/97,22,72/103,50,70,65,90,115,117,112,116,108,113;20,36,38,27,37,2,52,77,92,47,97,21,22/25/90,32,57,80,82,75,81,86,87,85,95/120,45,70;3/5/87/110/90/96;36,57,82,25,29,2,102,27,32,37,38/91,90,92/119,1,6,28,100,54,74,50,52,58,59,51,56,16,66,15,41;32,56,58,5,9,7,57,14,114,38,39,37,42/91,90,92,2,22,8,20,10,12,1,26,11,36,76,86/99,75,81;3/11,25,29,57,58,50,54,56,71,26,51,5,9,1,6/37,36,38/91,90,92,19,115/102;11,58,59,57,82,2,7,10,12/29/48,121,123,96,120/72;9,56,58,32,57,2,22,5,7/114,26,28,27,42,37,38,8,20,10,12,14,39/94,90,92,84,89;16/32,25,26,50,54,56,58,82,92,52,77,36,38,27,37,10,14,8,9,2,12,7,57/91,90,94;3,36,37,6,9,38,63,10,14,12,16,8,13/50/53,56,57,58,73/120,121,123;8,5,6/29/72,58,59,57,82,36,38,32,37,47,122/120,121,123"
theorem extraSafe97 : Book [124,93] [33,31,0,62] extraBits97 :=
  computed (reorder (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF017.T3) (TriGrid.leaf Cube5.FamilySide.AnchorF017.T4)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF017.T5) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF017.T6) (TriGrid.leaf Cube5.FamilySide.AnchorF017.T7)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF017.T8) (TriGrid.leaf Cube5.FamilySide.AnchorF017.T9)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF017.T10) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF017.T11) (TriGrid.leaf Cube5.FamilySide.AnchorF017.T12))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF017.T13) (TriGrid.leaf Cube5.FamilySide.AnchorF017.T14)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG000.T0) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG000.T1) (TriGrid.leaf Cube5.FamilySide.AnchorG000.T2)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG000.T3) (TriGrid.leaf Cube5.FamilySide.AnchorG000.T4)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG000.T5) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorG000.T6) (TriGrid.leaf Cube5.FamilySide.AnchorG000.T7))))))) (by decide +kernel)

end Cube5.Mixed

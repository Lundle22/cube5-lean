import Cube5.FamilySideAnchorB
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def extraBits0 : Nat := gridNum% "1/10/74,78,88,2,102,112,122,27,37,92,117,3,13,32,107,103,83,38,113,17,19,18,43,63,68,57,58,56,66,71,73;1/10/25/70/122,29,54,2,22,77,79,50,51,80,90,3,53,75,87,85,86,78,88,81,83,7,57,82,92,72,97;1/10/50,5,30,55,70/114,65,90,105,115,110,111;1/25,10,110,30,35/92,71,74,45,70,85,95,40,90,2,102,3,13,27,37,18,68,42,43,15,41,65,66,112,122,67,117/22;1/10/66,14,19,6,9,5,30,2,22,7,107,25,35,56,57,50,55,45,95,70,74,51,71/92/117,112,122;1/10/89,109,119,39,114;10/50,36,38,37,47,25,27,29,79,1,26,51,54/70/78,32,57,28,52,7,22,2,102,72,122,92,97,76,77,3,53,83,88/90;10/38,2,22,7,57,72,122,32,47,1,16,11,86,36,37/59,66,68,69,74;10/38,2,22,7,57,32,47,36,37/53,25,27,1,26,3,28,50,51/70/72,97,122;26,1,76/32,17,19,18,68,27,102,112,122,101,61,41,43,2,22,7,107,92,117,37,42/74,85,90,10,110,57,58,30,35,51,56,45,95,70,71;1/3/26/12/66/71,85,90,10,110,30,35,45,95,70,74;1/10/50/70/114,72,122,92,97,85,87,11,86,111,113;1/9,29,79,51,54,50,70,30,55,5,8/10/92/122,72,97;1/10/19,72,122,2,22,16,17;1/25/10/60;1/3/4,29,54/112,30,35,10,110,85,90,45,95,70,74,66,71,56,58,7,57,107,122/17,32,37,92,117,27,102,2,22;1/10/20;1/10/21;1/10/23;1/10/24"
theorem extraSafe0 : Book [124,93] [33,31,0,62] extraBits0 :=
  computed (reorder (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout0) (TriGrid.leaf Cube5.FamilySide.AnchorB.layout1)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout2) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout3) (TriGrid.leaf Cube5.FamilySide.AnchorB.layout4)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout5) (TriGrid.leaf Cube5.FamilySide.AnchorB.layout6)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout7) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout8) (TriGrid.leaf Cube5.FamilySide.AnchorB.layout9))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout10) (TriGrid.leaf Cube5.FamilySide.AnchorB.layout11)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout12) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout13) (TriGrid.leaf Cube5.FamilySide.AnchorB.layout14)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout15) (TriGrid.leaf Cube5.FamilySide.AnchorB.layout16)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout17) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout18) (TriGrid.leaf Cube5.FamilySide.AnchorB.layout19))))))) (by decide +kernel)

end Cube5.Mixed

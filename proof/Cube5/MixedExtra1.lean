import Cube5.FamilySideAnchorB
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def extraBits1 : Nat := gridNum% "1/10/34;1/10/44;1/10/46;1/10/48;1/10/49;1/10/64;1/10/84;1/10/94;1/10/96;1/10/98;1/10/99;1/10/100;1/10/104;1/10/106;1/10/108;1/10/116;1/10/118;1/10/120;1/10/121;1/10/123"
theorem extraSafe1 : Book [124,93] [33,31,0,62] extraBits1 :=
  computed (reorder (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout20) (TriGrid.leaf Cube5.FamilySide.AnchorB.layout21)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout22) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout23) (TriGrid.leaf Cube5.FamilySide.AnchorB.layout24)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout25) (TriGrid.leaf Cube5.FamilySide.AnchorB.layout26)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout27) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout28) (TriGrid.leaf Cube5.FamilySide.AnchorB.layout29))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout30) (TriGrid.leaf Cube5.FamilySide.AnchorB.layout31)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout32) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout33) (TriGrid.leaf Cube5.FamilySide.AnchorB.layout34)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout35) (TriGrid.leaf Cube5.FamilySide.AnchorB.layout36)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout37) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorB.layout38) (TriGrid.leaf Cube5.FamilySide.AnchorB.layout39))))))) (by decide +kernel)

end Cube5.Mixed

import Cube5.FamilySideAnchor
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid Packed
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def bits1 : Nat := gridNum% "1/22/46;1/22/48;1/22/64;1/22/84;1/22/94;1/22/96;1/22/98;1/22/99;1/22/100;1/22/106;1/22/108;1/22/116;1/22/118;1/22/119;1/22/120;1/22/121;1/22/123;65,111,114,105,110,90,115/70,5,30,50,55/86,2,22,7,57,1,16,32,47,37,38,11,36/122,3,53,83,88,78,79,77,92,72,97;10,25,30,35,110/66,27,37,2,102,52,54,32,107,57,58,51,56/74,85,90,45,95,70,71/122,3,13,43,68,18,19,17,92,112,117;25,10,110,30,35/43,3,13,18,68/22/74,85,90,32,107,57,58,45,95,1,76,51,56,70,71/122,2,102,27,37,42,92,112,117"
theorem check1 : Book [124,93] [33,31,0,62] bits1 :=
  computed (reorder (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.Anchor.layout20) (TriGrid.leaf Cube5.FamilySide.Anchor.layout21)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.Anchor.layout22) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.Anchor.layout23) (TriGrid.leaf Cube5.FamilySide.Anchor.layout24)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.Anchor.layout25) (TriGrid.leaf Cube5.FamilySide.Anchor.layout26)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.Anchor.layout27) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.Anchor.layout28) (TriGrid.leaf Cube5.FamilySide.Anchor.layout29))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.Anchor.layout30) (TriGrid.leaf Cube5.FamilySide.Anchor.layout31)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.Anchor.layout32) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.Anchor.layout33) (TriGrid.leaf Cube5.FamilySide.Anchor.layout34)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.Anchor.layout35) (TriGrid.leaf Cube5.FamilySide.Anchor.layout36)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.Anchor.layout37) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.Anchor.layout38) (TriGrid.leaf Cube5.FamilySide.Anchor.layout39))))))) (by decide +kernel)

end Cube5.Mixed

import Cube5.FamilySideAnchorF015
import Cube5.FamilySideAnchorF016
import Cube5.MixedReorder
import Cube5.TriNumeral

namespace Cube5.Mixed
open TriGrid
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def extraBits94 : Nat := gridNum% "3,28,53/82,6,9,2,7,50,70,5,55,112,116,105,108,22,72,57,107,92,97/63,32,47,36,37,13,38;44,117,122,7,107,38,39,32,37,42,43/55,10,110,56,57,25,35,5,30/99,36,86,45,95,21,41,70,71,61,66,58,73,51,53,54,59,49,74;107,54,79,25,29,36,38,27,37,2,77,47,97,32,57,102,122/116/99,24,49;25/99,20,22,24,49/105,106,112,100,115/119,116,117;3/34,79,84,64,94/109,72,97,117,122,2,22,57,107,7,8,9,59;36,11,86,117,122,57,107,32,47,37,38/79/94,72,97,2,22,10,12,9,14,19,119;28,25,26,53,78/50/100/114/90/47,117,122,57,107,27,32,72,97/70;3/46,2,17,7,107,32,37,45,47/101/110,25,30,10,35/117,102,112;25/37,103,104,1,6,21,101,10,14,11,61,36,38,77,92,2,52,57,82,27,32/90/119,109,114/120,122,123;3/100,65,90,50,70,30,55,105,115/112/72,97,122;19/38,36,37/52/57/72/92/106,5,30,105,107/114;106/13,5,55,25,30,10,35,110,114,36,37,38,113/47,2,52,17,22,72,97,8,9,7,57,27,32;3/8/9,10,110,25,35,5,30,73,74,2,17,50,70,55,56,112,117,57,107,6,7/46;47,36,38,5,6,2,22,7,57,97,122,32,37/74,50,65,70,72,66,71,55,56,59,69/116;3/19/57/72/92/108,50,70,5,55,105,107/122;19/38,36,37/57/72/92/114/116,107,122,50,70,65,90,115,117;4/97,70,74,22,72/114/120,57,107,32,47,5,55,25,30,10,110,35,37,36,86,3,78,21,61,101,103,102,117,121,122;58,97,122,2,102,50,52,37,47,51,66,53,63,112,117,32,107,56,57/86/19,84,64,44,69/94;1/18,43,68/44,64,94,29,34/66/92,117,122,57,107,22,72,82,97;64/117,2,22,4,8,10,12,14,19,6,9,7,57,72,97,107,122/119"
theorem extraSafe94 : Book [124,93] [33,31,0,62] extraBits94 :=
  computed (reorder (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF015.T23) (TriGrid.leaf Cube5.FamilySide.AnchorF015.T24)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF015.T25) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF015.T26) (TriGrid.leaf Cube5.FamilySide.AnchorF015.T27)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF015.T28) (TriGrid.leaf Cube5.FamilySide.AnchorF015.T29)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF015.T30) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF015.T31) (TriGrid.leaf Cube5.FamilySide.AnchorF015.T32))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF015.T33) (TriGrid.leaf Cube5.FamilySide.AnchorF015.T34)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF015.T35) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF015.T36) (TriGrid.leaf Cube5.FamilySide.AnchorF015.T37)))) (TriGrid.join (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF015.T38) (TriGrid.leaf Cube5.FamilySide.AnchorF015.T39)) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF016.T0) (TriGrid.join (TriGrid.leaf Cube5.FamilySide.AnchorF016.T1) (TriGrid.leaf Cube5.FamilySide.AnchorF016.T2))))))) (by decide +kernel)

end Cube5.Mixed

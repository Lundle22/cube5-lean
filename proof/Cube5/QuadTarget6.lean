import Cube5.QuadCatalog
import Cube5.EAttackQuadTarget6

namespace Cube5.QuadMask

set_option maxHeartbeats 6000000

def target6 : List Nat := [
  pairGrid% "5/21/57,72,52/109,123,122,88,10,124,114,107,105,84,9/117,119,94,23,19,15,3,120,113,110,108,93,18,118,115",
  pairGrid% "1/12/25,113,108,118,93,55,5,49,45,43,30/27/99,87,75/115,39,37,111,109,107,101,85,35,117,116,110,105",
  pairGrid% "8,23,3/25,49,37/76,101,26/121,43,18,118,117,116,111/122",
  pairGrid% "12,21,16,76,1,37,28,26,25,49,29,94,44,19,15,22,17/86/87/97/111,118,117,96,71,121,116",
  pairGrid% "15,81,6,107,106,105,63,61,55,85,60,9,5,120,110,23,21,12,8,3,1,115,90,18,16/27/34,84,59/99,87,75/111,116,101/119,93,43,118,117,44,19",
  pairGrid% "9,97,77,18,93,87,106,81,6,5/21,48,23,3,19,15,12,8,16,1/25,49,37,35,30/34,73,123,113,108,107,99,79,109,84/122,43,118,117,116,111,121,120",
  pairGrid% "16,90,65,21,19,15,1/78,69,59,70,54,73,58,53,3/87/98/108/113",
  pairGrid% "23/25,49,37/36,88,10/77/81,111,101,21,7,5,1,106,6/108,90,15,120,117,116,115,93,55,43,30,118,113,107,105",
  pairGrid% "8,37,25,49,44,94,79,34,29,12,9,5,4/18,110,35,64,60,113,108,61,51,118,117,66,65,119,69,19,15/21,16,1/83/107/120",
  pairGrid% "6,21,9,7,1/15,23,3,12,8,19,16/56,43,37,45,25,121,111,99,87,30,5,106,81,58,55/108,117,116,115,110,93,18,118,113,107,105",
  pairGrid% "19,111,101,117,116,49,37,118,115,43,23,3,18,15/80,30,25,99,97,40,95,90/87/108",
  pairGrid% "8/16,13,10,19,17,11,1/39/51/77/80,96,37,25,21,90,49,46,15,45,40,55,30/87/108",
  pairGrid% "6,116,111,106,81,21,1/15,90,40,19,18/26/82/83,98,78/93,123,121,120,105,117,115,113,108,118,43",
  pairGrid% "12,19,15,1,16,8/26/66/81,116,111,55,30,21,106,80,6/83,63,53,123,73,98,82,78/96/118,110,105,90,65,117,115,113,108"]

theorem chosen6 : Catalog [31,62,104] [112,41,24,91,33,0] target6 := by
  unfold target6
  refine prepend (lift Cube5.EAttack.QTarget6_0 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget6_1 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget6_2 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget6_3 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget6_4 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget6_5 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget6_6 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget6_7 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget6_8 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget6_9 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget6_10 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget6_11 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget6_12 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget6_13 (by decide +kernel)) ?_
  simp [Catalog]

end Cube5.QuadMask

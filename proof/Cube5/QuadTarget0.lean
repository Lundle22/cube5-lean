import Cube5.QuadCatalog
import Cube5.EAttackQuadTarget0

namespace Cube5.QuadMask

set_option maxHeartbeats 6000000

def target0 : List Nat := [
  pairGrid% "1/5/9/35/50/59/117,17,15,44,19,119,115",
  pairGrid% "6,121,116,71,51,106,56,21,9,5,1/19/54/80,119,117,120,115,59,57,105,90,75,55/108",
  pairGrid% "12/19,90,40,21,1,16,15/39,74,69,59,9,34,29/78/111,61,60,117,116,102,101,63,13,115,113,108,100,98,48,123,120,96,81,46,6,121,106",
  pairGrid% "1,38,13,113,108,123,120,102,52,121,106,96,81,78,77,28,27,9,8,76,26,21,6/15,79,29,12,4,90,40,19,16/50,65,55/116,117,115,111,101",
  pairGrid% "19,111,101,117,116,76,26,115,21,12,8,1,16,15/75,28,27,102,52,29,4,95,79,77/80,65,50,40,105,90,55/83/108",
  pairGrid% "15,9,7,8,3,90,40,19,18/22,72,47,17,12/30/74,69,54/87/107",
  pairGrid% "9/19/22/59/106,45,30,90,85,40,35,115,110,99,75,11,1,107,105,81,6/111,108,103,118,117,96,21,121,116",
  pairGrid% "19/87,23,3,1,106,43,18,6,93,81/111,11,119,118,46,21,121,116/124,67,52,120,115,58,57,108,107,105,103,73,59,48,9,123,122,114,109",
  pairGrid% "2/15,6,1,90,40,19,16/59,39,29,34,9/81,46,21,123,121,120,115,102,100,105,101,30,106,83,80,56/118,111,38,13,117,116,113,108",
  pairGrid% "12,20,4/21,65,40,19,15,16,1/25,47,27,43,37,35,30/63/86/117,120,115,107,105,113,111,108,106,93,18,118,116",
  pairGrid% "21,17,2,116,111,49,48,20,19,15,12,121,46,16,1/87/94,59,9,118,117,34,119,44/108/114,74,69,61,60,38,35,29,64,39",
  pairGrid% "12/19,90,40,8,3,18,15/36/74,69,54/116,87,82,92,32,16,1,123,122,108,103,96,21,121,118,117,111",
  pairGrid% "16,17,15,11,1/49,37,25/66,63,60,61,51/93,23,3,43,18/99,87,75/106,117,116,124,123,118,113,55,5,121,108,105,101,81,6",
  pairGrid% "1,99,87,106,81,9,5,21,6/3/49,37,25/51/74,67,52,73,72,69,59/117,93,43,118,113,57,7,108,107,121,114,111,109,119,116",
  pairGrid% "8,85,77,75,28,26,79,29,23,18,12,4/21,19,15,16,1/50/61/117,90,80,55,113,110,108,105,65,40,118,115",
  pairGrid% "16,45,30,90,40,22,17,20,19,15,12,11,1/53/70/106,85,35,115,110,99,96,75,21,8,7,121,111,107,105,81,6/118,117,116,108,103",
  pairGrid% "8,99,89,109,84,22,17,23,9,7,3/45/50/64,63,61/93,113,103,19,15,118,87,75,18/116,110,108,107,105,96,81,21,6,121,117,115,106",
  pairGrid% "3/15/21,121,111,99,87,106,81,9,5,6,1/25,35,30/37,73,69,67,53,93,68,49,43/107,117,116,119,118,114,113,72,56,55,52,109,108,57,7",
  pairGrid% "9/16,23,3,21,18,15,1/55,49,37,35,25,30,5/66,99,87,93,72,52,43,68,67/116,44,19,121,119,117,111",
  pairGrid% "1,9,5,21,6/23/87,35,30,73,69,67,53,49,25,68,43,99,93/97/107,72,52,57,55,121,111,81,56,106/109,118,117,116,113,119,114,108",
  pairGrid% "9/21/22,47,37,82,42/25,85,80,99,75,105,93,5,49,43,35,30/74/119,23,19,15,3,123,113,108,107,18,118,117,114,109",
  pairGrid% "8,23,12,9,5,4,3/30/58,79,29,70,54/93,49,37,16,15,87,75,43,18/106,113,108,120,118,117,115,21,11,116,107,105,101,81,6",
  pairGrid% "15/80,119,114,109,72,52,49,37,5,57,56,35,25,95,90,55,30/87,99,75/107,118,117,21,1,123,116,113,111,81,6,108,106",
  pairGrid% "21,22,9,7,5,15,12,8,16,1/86,121,116,111,11/87/95,90,85/107/119,55,50,108,103,66,65,17,118,117,69,19",
  pairGrid% "16,93,43,23,3,21,18,15,12,4,1/49,37,25/58,84,72,67,9,59,57/81,114,109,119,117,116,111,107,105,8,5,106,6/90"]

theorem chosen0 : Catalog [31,62,104] [112,41,24,91,33,0] target0 := by
  unfold target0
  refine prepend (lift Cube5.EAttack.QTarget0_0 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_1 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_2 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_3 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_4 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_5 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_6 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_7 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_8 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_9 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_10 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_11 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_12 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_13 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_14 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_15 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_16 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_17 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_18 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_19 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_20 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_21 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_22 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_23 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget0_24 (by decide +kernel)) ?_
  simp [Catalog]

end Cube5.QuadMask

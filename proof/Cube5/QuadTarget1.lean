import Cube5.QuadCatalog
import Cube5.EAttackQuadTarget1

namespace Cube5.QuadMask

set_option maxHeartbeats 6000000

def target1 : List Nat := [
  pairGrid% "8,107,57,35,25,55,30,21,17,7,1,23,16,12,9,5,3/15,99,87,49,37,119,93,44,43,19,18/66,72,52,68,67/116,115,100,81,6,106,105,113,108,121,118,117,111",
  pairGrid% "12,23,21,19,15,9,5,3,1,16,8/25,108,107,85,75,105,80,49,43,35,30/42,82,47,37,22/74/117,116,111,106,6,99,81,123,114,113,109,93,18,119,118",
  pairGrid% "15,107,57,17,9,7,5,23,21,12,8,3,1,18,16/87,72,52,67,66,49,37,68,43,99,93/100,118,113,81,35,25,6,108,106,55,30,115,105/116,44,19,121,119,117,111",
  pairGrid% "9/19,35,30,90,40,21,1,16,15/76,99,87,101,77,75,26/116,61,60,73,63,78,68,65,53,113,103,67,17,121,118,117,111",
  pairGrid% "3/5,87,75,108,107,106,84,81,72,67,21,9,109,57,7,6/19,73,53,69,68,90,65,12,8,1,16,15/38/111,76,26,121,101",
  pairGrid% "1,9,12,8,21,16/19,23,3,18,15/74/108,116,111,106,81,35,25,6,30,5,107,105/123,82,22,85,80,47,42,114,109,99,75,49,37,119,117,93,43,118,113",
  pairGrid% "8,23,12,9,5,4,3/21,87,75,49,37,93,43,18,15,16,11/30/54,79,70,58,29/115,118,113,81,6,108,107,106,101,120,117,116,105",
  pairGrid% "1,21,11/8,99,87,106,81,23,16,12,9,6,3/45/100,124,123,121,116,108,107,120,105,102,101/115,49,37,113,103,93,43,19,18,118,117,65,15",
  pairGrid% "8,21,1,23,16,12,9,5,3/15,123,113,118,43,19,18/35,82,22,85,75,47,42,105,80,49,37,30,25/74/116,99,93,114,109,108,107,81,6,119,117,111,106",
  pairGrid% "8,117,116,118,113,108,107,106,93,81,43,21,19,18,6,23,16,12,9,5,3/25,48,47,49,37/29/70,99,87,85,75,90,15,65,60/121,111,101",
  pairGrid% "1,21,11/5,19,18,45,23,16,12,3,105,30,9,8/100,93,49,43,37,124,118,90,75,65,25,15,120,115,102,101,80,40/106,123,117,113,103,99,87,121,116,108,107,81,6",
  pairGrid% "5,72,67,83,57,8,7/21/25,85,10,35,30,26/28,27",
  pairGrid% "9/15,35,30,21,1,90,40,19,16/111,99,87,77,75,76,26,121,101/116,61,60,73,63,78,68,65,53,113,103,67,17,118,117",
  pairGrid% "1,9,5,12,8,21,16/15,117,115,118,43,23,3,19,18/47,82,49,25,22,42,37/86,99,93,89,87/108,110,100,123,113,107,105",
  pairGrid% "8,21,19,15,1,23,16,12,9,5,3/25,93,18,49,43/38,88,13/96,90,87,84,80,79,75,99,95",
  pairGrid% "12/49,9,5,81,67,57,6,107,106,73,72,113,108,70,45,124,118,93,20,47,46,43,37/65,90,15/116,48,23,11,1,123,120,103,102,96,21,121,117,115,101",
  pairGrid% "15,113,108,118,43,19,18/22/27/87/106,120,110,72,67,117,115,59,57,21,9,5,1,116,111,56,6/107",
  pairGrid% "2/3,103,53/21,11,1/27/50/61/108,124,114,69,19,119,117,118,113",
  pairGrid% "21/57,19,15,9,17,7,122,2,107,32/74/117,29,26,35,25,8,30,5,110,105,119,115",
  pairGrid% "19,48,23,123,120,121,111,117,116,119,69/44,47,45,37,25,49,39/75,21,11,9,5,106,6,87,81/108,102,101,93,84,43,34,118,109,107,103",
  pairGrid% "15,90,40/35,49,37,30,25/68,61,60,44,19,73,69,65,63/93,72,52,27,2,77,75,57,5,99,87,83,78/106,123,119,118,113,21,1,116,111,108,107,81,6",
  pairGrid% "3/10/21,119,115,90,69,17,2,19,15,12,8,16,1/50/111,113,108,118,117,103,102,116,101",
  pairGrid% "16,23,9,5,3,21,19,15,12,8,1/42,49,43,82,47,37,22/74/99,35,25,123,113,105,30,118,85,80,18,93,75/111,114,109,119,117,108,107,81,6,116,106",
  pairGrid% "12/19/23/69,82,22,47,42,49,37,43,68,65/106,35,25,105,85,80,30,99,75,21,9,5,1,116,111,108,107,81,6/117,123,114,113,109,93,119,118",
  pairGrid% "18,82,22,85,80,47,42,99,75,49,37,93,43,23,19,15,3/21,9,12,8,16,1/69,68,65/108,116,111,106,81,35,25,6,30,5,107,105/123,114,109,119,117,118,113"]

theorem chosen1 : Catalog [31,62,104] [112,41,24,91,33,0] target1 := by
  unfold target1
  refine prepend (lift Cube5.EAttack.QTarget1_0 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_1 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_2 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_3 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_4 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_5 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_6 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_7 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_8 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_9 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_10 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_11 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_12 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_13 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_14 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_15 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_16 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_17 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_18 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_19 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_20 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_21 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_22 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_23 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget1_24 (by decide +kernel)) ?_
  simp [Catalog]

end Cube5.QuadMask

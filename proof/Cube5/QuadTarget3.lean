import Cube5.QuadCatalog
import Cube5.EAttackQuadTarget3

namespace Cube5.QuadMask

set_option maxHeartbeats 6000000

def target3 : List Nat := [
  pairGrid% "5/21,110,60,95,85,116,111,99,75,106,81,6,1/25,23,17,16,3,93,18,43,37/34,90,15,118,117,115,113,68,65,63,61,119,114,108,107,74,69,64,19,109,59,49,44",
  pairGrid% "1,93,87,85,43,119,118,86,61,116,111,99,75,106,81,9,5,51,26,21,6/15/19,69,44/50,54,53/107,101,100,113,103,109,108",
  pairGrid% "8,108,103,43,23,3/75,117,116,113,118,18,93,87/94,74,59,49,44,99,89,69,64,34,19/111,77,27,102,100,63,60,121,101,86,61",
  pairGrid% "1/11/15,119,117,92,45,44,30,90,40,19,17/22/116,67,58,55,52,57,5,109,107,123,120,110,108,105,103,121,118,115,111",
  pairGrid% "16,116,111,121,96,9,5,21,19,15,12,8,1/92,118,115,117,17/93,103,78,69,65,23,3,68,18/108,119,114,98,48,123,113,109,107",
  pairGrid% "19/87,122,72,97,96,99,92,77,75/111,70,65,105,55,21,9,5,1,108,107,81,6,116,106/119,14,11,63,37,25,13,113,103,93,43,118,117,114,109",
  pairGrid% "10/21,22,17,9,7,19,15,12,8,16,1/37,49,25/100/108,99,75,64,63,81,61,11,6,111,106,92,42,117,116,118,113",
  pairGrid% "3,19,15,103,78,23,18/21,9,5,116,111,12,8,121,96,16,1/98,123,48/108,92,69,65,17,119,117,115,114,93,68,118,113,109,107",
  pairGrid% "6,79,78,87,75,68,59,58,50,81,56,21,16,9,5/19,93,43,18,15/38,39,37/108,118,117,116,111,107,106",
  pairGrid% "1/8,87,75,93,43,18,9,5,3/15,7,2,19,17/21/49,37,25/55/59/86,119,117,116,101,111,89,85,61",
  pairGrid% "9/15,121,96,3,21,12,8,1,19,16/82/87/95/108/113/116,123,48,69,65,23,68,18,118,115,111,101",
  pairGrid% "16,105,30,6,5,21,19,15,12,8,1/86,74,73,71,64,63,51,89,87,61,11/93,23,3,99,75,43,18/106,72,67,118,117,113,103,57,55,116,111,109,108,81,56",
  pairGrid% "15,121,96,21,12,8,1,19,16/18,123,117,115,113,108,48,118,23,3/35/93,98,95,69,65,99,75,68/106,119,114,9,5,116,111,109,107,81,6",
  pairGrid% "25,19,17,90,15,49,40,37,30/38/81,16,12,71,66,59,55,21,9,8,1,99,87,56,6/108,78,3,117,116,103,102,51,26,115,111,101,100,106,105",
  pairGrid% "8,105,30,21,1,16,12,6,5,3/18,99,75,49,37,93,43,23,19,15/36/116,74,73,72,67,71,57,55,51,109,108,107,103,81,56,118,117,111,106",
  pairGrid% "15,70,54,69,66,90,65,19,17/25,23,3,93,18,43,37/30,116,115,88,13,118,113,16,12,108,107,9,8,105,5/81,121,101,21,1,106,87,6/99,75",
  pairGrid% "12,23,21,19,15,9,5,3,1,16,8/69/87,43,18,99,93/88/111,85,75,123,108,80,30,118,117,107,105,81,6,116,106",
  pairGrid% "3/21,105,30,90,65,9,5,15,12,8,16,1/75/87/94,37,25,79,61,60,49,34,29,17,64,44,19,4/107",
  pairGrid% "15,49,37,43,23,3,19,18/36/81,105,74,73,72,67,30,16,12,71,57,55,51,21,8,5,1,99,75,56,6/116,109,108,107,103,93,118,117,111,106",
  pairGrid% "1,87,77,92,17,119,117,43,18,116,111,93,75,106,81,21,6/8,19,15,23,16,12,9,5,3/26/49,37,25/66,65,55,73,70,63,60,71,61,58,54/110",
  pairGrid% "1,37,25,49,48,96,46,19,15,12,8,21,16/67,72,68,65,57/74/77/84/99,87,75/108,121,111,118,116,119,114,124,120,123,113",
  pairGrid% "10/12,21,19,15,6,5,1,17,16,8,7/30/111,109,9,93,87,68,59,58,50,43,18,118,117,108,107,81,56,116,106",
  pairGrid% "5,72,67,37,107,90,85,57,35,25,80,30,9,7/16,49,93,43,23,3,21,19,18,12,8,1/66/106,123,118,117,113,99,75,116,111,108,105,81,6",
  pairGrid% "1,21,11/8,18,15,23,16,12,9,5,3/29/30/99,87,75/115,121,116,81,49,37,6,113,108,107,106,93,43,120,118,117,105",
  pairGrid% "3/15/19/59/87,72,57,113,103,67,65,118,68,93,75/96,106,81,9,5,6,1,99,97,46,21/116,108,107,114,109,121,119,117,111"]

theorem chosen3 : Catalog [31,62,104] [112,41,24,91,33,0] target3 := by
  unfold target3
  refine prepend (lift Cube5.EAttack.QTarget3_0 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_1 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_2 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_3 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_4 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_5 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_6 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_7 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_8 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_9 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_10 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_11 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_12 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_13 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_14 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_15 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_16 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_17 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_18 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_19 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_20 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_21 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_22 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_23 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget3_24 (by decide +kernel)) ?_
  simp [Catalog]

end Cube5.QuadMask

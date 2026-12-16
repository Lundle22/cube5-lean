import Cube5.QuadCatalog
import Cube5.EAttackQuadTarget2

namespace Cube5.QuadMask

set_option maxHeartbeats 6000000

def target2 : List Nat := [
  pairGrid% "15/19/38,37,35/87,117,115,118,98,96,18,99,93/107,120,110,30,5,108,105",
  pairGrid% "2/19,124,118,117,114,119,69/21,11,1/27/50/61/108,53,3,113,103",
  pairGrid% "1,116,111,99,93,106,81,21,6/8,19,15,23,16,12,9,5,3/42,49,43,82,47,37,22/108,85,75,35,25,80,30,107,105/123,114,109,69,65,119,117,68,18,118,113",
  pairGrid% "1,116,111,99,93,106,81,21,6/8,85,75,105,80,19,15,23,16,12,9,5,3/42,82,47,37,22/49,35,30,18,43,25/119,69,65,123,113,108,107,68,118,117,114,109",
  pairGrid% "8,19,15,23,16,12,9,5,3/25,82,22,47,42,49,37,35,30,27,26/58,85,75,105,80,59,55/106,43,18,123,118,117,113,99,93,21,1,116,111,108,107,81,6",
  pairGrid% "10/12,118,116,119,115,90,69,21,19,15,1,16,8/50/93/111,113,108,73,48,123,122,103,102,121,101",
  pairGrid% "15,85,75,22,7,115,90,19,17/21,23,3,12,8,16,1/74/106,99,93,9,5,116,111,108,107,81,6/110,63,61,60,35/113,114,109,49,37,119,117,43,18,123,118",
  pairGrid% "9,49,37,43,18,116,111,99,93,106,81,6,5/21,23,3,19,17,12,8,16,1/66/97/108,110,35,85,75,90,15,118,115,119,114,123,113,109,107",
  pairGrid% "16,9,7,21,19,15,12,8,1/25/32/42/55/111,99,87,108,107,81,6,121,106/123",
  pairGrid% "15,49,37,40,25,55,30,22,120,105,12,11,8,1,115,90,19,16/66,63,60,61,51/106,17,99,87,9,7,116,108,107,101,81,6/123,119,117,122,121,118,113",
  pairGrid% "3/6,116,111,106,81,21,1/16,90,40,19,15/25,49,37,35,30/68/89/97/113/117",
  pairGrid% "1,64,60,61,36,116,111,49,48,121,46,21,6/8,19,15,20,16/29,118,117,74,59,119,69,44,34/85/108",
  pairGrid% "1,116,111,99,93,106,81,21,6/8,85,75,35,25,80,30,23,16,12,9,5,3/15,82,22,47,42,49,37,43,19,18/69,114,109,119,117,118,68,65/123,107,105,113,108",
  pairGrid% "1,123,118,117,113,85,80,116,111,108,99,75,106,81,21,6/8,23,16,12,9,5,3/15,82,22,47,42,49,37,93,43,19,18/58,27,26,107,35,25,105,30,59,55",
  pairGrid% "1,17,15,21,16/94,119,114,109,9,84,44,19/99,63,61,110,60,37,25,23,3,95,85,43,18,93,79,75/116,74,59,118,113,69,68,108,107,90,81,65,6,117,115,111,106",
  pairGrid% "8,3/18,103,87,75,63,93,43,23/74,69,59/86,64,60,111,61/116,77,27,113,108,102,100,121,118,117,101",
  pairGrid% "8,23,9,5,3/10/25,42,27,49,37/55/93,19,15,43,18/99,87,75/121,81,6,107,106,118,117,113,108,123,122,116,111",
  pairGrid% "19,21,1,16,15/25,53,3,105,93,78,55,83,5,72,57,92,67,17,2,42,32,49,37/38,36,35/111,99,87,77,75,108,107,81,76,51,6,106,101",
  pairGrid% "15,9,7,23,21,12,8,3,1,18,16/50/93,27,26,35,25,30,5,107,105,113,108,106,49,37,6,118,99,81,43/114/116,115,110,122,120,121,119,117,111",
  pairGrid% "5,9,7/16,21,19,15,12,1/20,79,29,4/106,121,116,81,6/114/117,92,17",
  pairGrid% "21,77,75,76,51,19,15,16,1/36,38,35/87,92,49,25,2,37,32,42,17,105,72,67,55,57,53,5,3,83,78,99,93/107,111,101,81,6,108,106",
  pairGrid% "15,118,23,3,19,18/35/75,69,65,9,5,1,106,68,6,93,81/98,119,114,109,107,113,108,123,99,95,48/116,12,8,16,96,21,121,117,115,111",
  pairGrid% "21,22,17,19,15,12,8,16,1/25,49,37/64,63,61/81,116,111,9,7,106,99,75,6/100/108,124,114,92,42,119,117,118,113",
  pairGrid% "19/92/93,14,11,114,109,63,13,119,113,103,37,25,118,43/96/111,70,65,105,55,21,9,5,1,117,108,107,81,6,116,106",
  pairGrid% "6,94,79,116,111,99,93,106,81,21,1/15,74,59,44,19,69,68,90,65,17,16/108,37,25,23,3,119,117,115,114,84,43,18,9,118,113,109,107/110,95,75,63,61,85,60"]

theorem chosen2 : Catalog [31,62,104] [112,41,24,91,33,0] target2 := by
  unfold target2
  refine prepend (lift Cube5.EAttack.QTarget2_0 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_1 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_2 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_3 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_4 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_5 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_6 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_7 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_8 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_9 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_10 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_11 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_12 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_13 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_14 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_15 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_16 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_17 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_18 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_19 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_20 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_21 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_22 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_23 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget2_24 (by decide +kernel)) ?_
  simp [Catalog]

end Cube5.QuadMask

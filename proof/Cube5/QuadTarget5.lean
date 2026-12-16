import Cube5.QuadCatalog
import Cube5.EAttackQuadTarget5

namespace Cube5.QuadMask

set_option maxHeartbeats 6000000

def target5 : List Nat := [
  pairGrid% "12/30,90,15,40,35/34/111,72,67,99,82,75,57,44,19,119,117,108,107,81,21,6,1,116,106,36,11",
  pairGrid% "15,19,18/29/38/85/106,16,12,123,122,21,8,7,1,121,111,81,6/108,67,52,83,57,30,5,107,105",
  pairGrid% "21,23,18,9,5,15,12,8,16,1/50/57,72,67,58,55/117,37,36,106,44,39,6,103,102,81,75,49,25,113,111,108,101,93,47,43,27,19,118,116,42,17",
  pairGrid% "1,47,37,113,108,42,17,118,117,103,102,116,101,87,75,106,81,21,6/8,19,15,23,16,12,9,5,3/10/49,63,61,69,64,93,54,18,4,44,43,29,25/110",
  pairGrid% "8,49,25,68,43,19,15,18,16,12,9,5,3/21,118,117,116,111,99,93,106,81,6,1/66,67,57,73,72,71,69,65,51/85/108,47,37,48,32,23,7,123,113,107,105",
  pairGrid% "5,103,102,43,18,111,101,99,93,106,81,9,6/21,23,3,19,15,12,8,16,1/25,113,108,118,116,117,17,47,42,49,37/38/69",
  pairGrid% "12,23,3,8/20,21,19,15,1,16/25,49,37/117,86,11,111,101,118,116/123,81,6,107,106,97,47,122,121,113,108",
  pairGrid% "8,107,57,35,25,55,30,18,17,15,7,23,16,12,9,5,3/21,118,115,113,100,108,105,99,87,106,81,6,1/66,49,37,93,72,52,43,68,67/117,121,111,44,19,119,116",
  pairGrid% "8,120,95,23,20,12,7,3/9,5/25,19,15,93,46,45,18,49,43/86/96,87,75,16,1,99,97,71,21",
  pairGrid% "1,21,11/8,16,12,9,7/15,19,18/42/88",
  pairGrid% "5,99,93,106,81,21,1,9,6/23,19,15,16,12,8,3/38/69/111,49,47,37,25,113,108,43,42,18,17,118,117,103,102,116,101",
  pairGrid% "12,123,48,23,21,19,15,9,3,1,16,8/32,66,51,73,71,72,67,5,57,47,37,7/49,69,65,68,18,43,25/85/111,113,108,99,93,118,117,107,105,81,6,116,106",
  pairGrid% "8,19,15,16,12,9,7/21,11,1/25,63,61,69,64,54,4,78,53,44,29,49,37,28,27/72/76,51,26/85",
  pairGrid% "8,19,15,23,16,12,9,5,3/25,47,37,32,7,121,107,117,116,113,108,118,18,49,43/66,65,64,63,55,70,61,54,51/85/96,111,105,99,93,106,81,6,1,71,21",
  pairGrid% "16,9,21,19,15,12,8,1/69/85/92,97,82/93,123,48,49,25,23,3,99,81,43,18/106,113,108,64,63,118,117,61,51,5,116,111,107,105,56,6",
  pairGrid% "1,116,111,75,106,81,21,6/8,19,18,23,16,12,9,5,3/64,63,61/66,99,93,43,69,68/115,72,67,59,57,45,35,32,7,113,108,107,103,55,30,118,117,110,105",
  pairGrid% "19,17,15/86/87,20,16,37,25,8,3,43,18,99,93/111,71,56,64,61,72,67,63,13,113,108,57,55,30,21,9,7,5,1,107,105,103,102,81,6,106,101",
  pairGrid% "12/27/36/81,120,115,95,63,61,45,30,25,105,60,55,40,20,15,109,90,80,21,9,5,1,106,99,75,6/118,111,107,101,49,37,117,116,113,108,93,43",
  pairGrid% "1,19,15,21,16/8,73,64,61,48,123,113,63,23,118,43,20,18,12,9,7,3/42,49,25,92,47,37,17/50/115,99,75,108,107,81,6,111,106,117,116",
  pairGrid% "6,118,117,64,63,116,111,61,51,106,56,21,9,5,1/19,99,81,49,25,93,43,18,3,12,8,16,15/69/85/92,97,82/108,48,23,123,113,107,105",
  pairGrid% "6,64,63,120,117,115,110,61,11,116,111,105,99,75,106,81,21,9,5,1/15,19,17/26/123,118,93,59,55,107,58,53,18,3,113,108,73,23",
  pairGrid% "16,21,20,19,15,12,1/88/106,93,75,8,5,111,101,81,6/118,67,57,72,47,122,121,49,25,23,3,123,117,116,113,43,18",
  pairGrid% "12,118,105,93,30,23,18,15,9,5,3,16,8/87,99,89,88,75/111,21,1,86,11/121,123,113,119,117,108,107,81,6,122,120,116,106",
  pairGrid% "3/25,12,8,16,15,19,44,29,49,37/35,110,85/81,116,111,21,9,5,1,106,84,83,6/107/108,102,77,57,52,67,65,69,119,117,118,113",
  pairGrid% "8,23,3/71/86/87/111,100,43,28,18,118,117,76,26,116,101"]

theorem chosen5 : Catalog [31,62,104] [112,41,24,91,33,0] target5 := by
  unfold target5
  refine prepend (lift Cube5.EAttack.QTarget5_0 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_1 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_2 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_3 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_4 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_5 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_6 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_7 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_8 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_9 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_10 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_11 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_12 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_13 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_14 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_15 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_16 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_17 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_18 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_19 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_20 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_21 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_22 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_23 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget5_24 (by decide +kernel)) ?_
  simp [Catalog]

end Cube5.QuadMask

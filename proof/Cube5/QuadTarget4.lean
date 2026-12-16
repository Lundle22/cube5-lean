import Cube5.QuadCatalog
import Cube5.EAttackQuadTarget4

namespace Cube5.QuadMask

set_option maxHeartbeats 6000000

def target4 : List Nat := [
  pairGrid% "3/15/19/59/93,72,57,113,103,67,65,118,87,75,68/111,99,97,21,9,5,1,108,107,96,81,46,6,121,106/116,114,109,119,117",
  pairGrid% "1,105,30,23,9,5,3,18,15,12,8,21,16/49,119,117,99,75,118,93,43,37/58,73,53/65/108,97,87,116,111,82,81,7,6,113,107,106,103",
  pairGrid% "15/23/86,21,1,111,88,11/87,99,89,75/116,105,30,123,113,9,5,122,120,108,107,81,6,121,119,117,106",
  pairGrid% "6,42,17,118,117,116,111,99,75,106,81,21,9,1/8,19,15,16,12,7/32,49,25,47,37/51/113,107,105,123,108",
  pairGrid% "16,21,20,19,17,12,1/25,85,60,49,37,35,30/40,90,15/64,63,61/106,113,108,118,115,110,100,99,75,9,8,116,111,107,105,81,6",
  pairGrid% "15,99,84,79,29,12,11,4,1,19,16/47,37,27/74/87,123,48,69,65,23,8,68,18,93,75/106,122,120,118,103,9,5,121,111,108,107,81,6",
  pairGrid% "1/9/67,23,3,115,19,18,7,2,117,69,65,17/96/100,120,110/108,114,109,49,37,35,25,119,68,43,30,5,118,113,107,105",
  pairGrid% "1/9/25,105,5,49,37,35,30/96/108,23,3,19,18,7,2,69,67,65,17,119,117,115,114,68,43,118,113,109,107/110,120,100",
  pairGrid% "9,72,67,82,57,7,5/19,43,37,30,25,49,45,123,87,75,69,65,48,93,68,23,3,18,15/111,119,117,116,101/124,118,113,108,107,121,120,114,109",
  pairGrid% "2/11,111,86,1/15,19,17/21,16/107/110/113/117",
  pairGrid% "1,23,3,19,15,12,8,21,16/32,49,25,9,5,107,47,37,7/51/67,70,65,56,55,72,57/85/108,43,18,118,117,99,93,116,111,81,6,123,113,106,105",
  pairGrid% "5,22,17,9,7/16,93,43,23,18,21,19,15,12,11,8/76,101,100,49,37,103,99,81,72,57,27,25,3,78,75,52,28,26,1/106,117,116,118,113,59,55,121,111,108,107,56,6",
  pairGrid% "8,90,85,84,80,106,81,21,17,15,1,16,12,9,6/25,119,117,118,93,43,37/34,44,19,124,94,49,29/67,59,58,57,52/108,86,11,116,111,121,120,123,113",
  pairGrid% "3/21,73,63,67,58,57,54,72,70,19,15,12,8,71,16,1/46,122,97,96,48,47/93/111,124,114,69,44,123,120,119,117,121,116",
  pairGrid% "8,65,21,19,15,1,16,12/49,37,25/75/88,63,13/111,81,6,107,106,120,113,108,105,90,123,122,117,115,121,116",
  pairGrid% "5,16,12,3,9,8/19,30,25,48,45,49,37,93,43,23,18,15/69/106,118,117,113,103,21,1,116,111,108,107,81,6/124,121,120",
  pairGrid% "16,59,55,72,57,117,67,23,3,17,15,12,8,1/21,9,5,6/36,49,47,42,25,39,37/106,103,102,111,101/118,119,116,113,108,43,18",
  pairGrid% "3,113,108,49,25,123,68,48,43,19,15,23,18/12,21,9,5,1,16,8/66,67,57,73,72,71,69,65,51/85/111,47,37,99,93,32,7,118,117,107,105,81,6,116,106",
  pairGrid% "8,23,16,12,9,5,3/21,64,63,71,61,59,55,106,56,6,1/74/117,39,36,25,47,37,18,15,42,17/119,103,102,99,81,49,113,111,108,101,93,43,118,116",
  pairGrid% "9,103,102,64,63,111,101,71,61,59,55,106,56,6,5/21,23,3,18,15,12,8,16,1/25,119,116,113,108,99,81,118,93,49,43/36,117,17,47,42,39,37/74",
  pairGrid% "1,9,5,19,15,12,8,21,16/48,107,105,113,108,18,3,123,23/49,66,51,73,71,72,67,57,7,47,32,37,25/85/117,99,93,81,69,65,6,111,106,68,43,118,116",
  pairGrid% "1,19,15,12,8,21,16/5,64,61,73,71,63,53,72,67,59,58,57,32,9,7/98,113,108,118,43,93,18,3,99,95,48,23/106,117,115,75,116,111,107,105,81,6",
  pairGrid% "8,95,45,20,12/21,19,15,16,1/36/115,64,61,63,13,113,108,81,6,123,122,121,111,107,106,85,75,120,117,116,105,90,65",
  pairGrid% "19,23,3,119,44,18,15/87,72,52,67,66,49,37,68,43,99,93/111,16,8,35,25,17,12,115,100,57,55,30,21,9,7,5,1,107,105,81,6,106/121,113,108,118,117,116",
  pairGrid% "6,103,102,111,101,99,93,106,81,21,9,5,1/16,47,37,117,42,23,3,17,15,12,8/49,119,116,113,108,118,18,43,25/50,58,54,70,55/73"]

theorem chosen4 : Catalog [31,62,104] [112,41,24,91,33,0] target4 := by
  unfold target4
  refine prepend (lift Cube5.EAttack.QTarget4_0 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_1 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_2 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_3 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_4 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_5 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_6 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_7 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_8 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_9 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_10 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_11 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_12 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_13 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_14 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_15 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_16 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_17 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_18 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_19 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_20 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_21 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_22 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_23 (by decide +kernel)) ?_
  refine prepend (lift Cube5.EAttack.QTarget4_24 (by decide +kernel)) ?_
  simp [Catalog]

end Cube5.QuadMask

import Cube5.Twin
import Cube5.Answers3Part0
import Cube5.Answers3Part1
import Cube5.Answers3Part2
import Cube5.Answers3Part3
import Cube5.Answers3Part4
import Cube5.Answers3Part5
import Cube5.Answers3Part6
import Cube5.Answers3Part7
import Cube5.Answers3Part8
import Cube5.Answers3Part9
import Cube5.Answers3Part10
import Cube5.Answers3Part11
import Cube5.Answers3Part12
import Cube5.Answers3Part13
import Cube5.Answers3Part14

namespace Cube5.TwinTables
open Packed
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem a3d0 : Branches [62,64,72,39,89,114] [124,0,91,83,100,14] (lineMask [1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,40,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,86,87,88,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,115,116,117,118,119,120,121,122,123]) :=
  takePair 41 [1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,40,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,86,87,88,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,115,116,117,118,119,120,121,122,123] [1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,40,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,86,87,88,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,115,116,117,118,119,120,121,122,123]
    (pairJoin (pairJoin (pairJoin a3b0 (pairJoin a3b1 a3b2)) (pairJoin (pairJoin a3b3 a3b4) (pairJoin a3b5 a3b6))) (pairJoin (pairJoin a3b7 (pairJoin a3b8 a3b9)) (pairJoin (pairJoin a3b10 a3b11) (pairJoin a3b12 a3b13)))) (by decide +kernel)

theorem a3d1 : Branches [62,64,72,39,89,114] [124,0,91,83,100,14] (lineMask [41]) :=
  takePair 37 [41] [1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,38,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,86,87,88,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,115,116,117,118,119,120,121,122,123]
    a3b14 (by decide +kernel)

theorem a3safe : Safe (On [62,64,72,39,89,114]) (On [124,0,91,83,100,14]) := by
  apply finish (merge a3d0 a3d1)
  · decide +kernel
  · unfold Bit; decide +kernel

theorem ready3 : Twin.Defend (On [62,64,72,39,89,114]) (On [0,91,83,100,14]) := by
  refine ⟨124, by unfold Free On; decide +kernel, ?_⟩
  rw [put_on]; exact a3safe

end Cube5.TwinTables

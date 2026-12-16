import Cube5.Twin
import Cube5.Answers9Part0
import Cube5.Answers9Part1
import Cube5.Answers9Part2
import Cube5.Answers9Part3
import Cube5.Answers9Part4
import Cube5.Answers9Part5
import Cube5.Answers9Part6
import Cube5.Answers9Part7
import Cube5.Answers9Part8
import Cube5.Answers9Part9
import Cube5.Answers9Part10
import Cube5.Answers9Part11
import Cube5.Answers9Part12
import Cube5.Answers9Part13

namespace Cube5.TwinTables
open Packed
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem a9d0 : Branches [62,64,72,2,92,122] [41,0,91,83,100,32] (lineMask [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,86,87,88,89,90,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,123]) :=
  takePair 124 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,86,87,88,89,90,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,123] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,86,87,88,89,90,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,123]
    (pairJoin (pairJoin (pairJoin a9b0 (pairJoin a9b1 a9b2)) (pairJoin a9b3 (pairJoin a9b4 a9b5))) (pairJoin (pairJoin a9b6 (pairJoin a9b7 a9b8)) (pairJoin (pairJoin a9b9 a9b10) (pairJoin a9b11 a9b12)))) (by decide +kernel)

theorem a9d1 : Branches [62,64,72,2,92,122] [41,0,91,83,100,32] (lineMask [124]) :=
  takePair 24 [124] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,86,87,88,89,90,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,123,124]
    a9b13 (by decide +kernel)

theorem a9safe : Safe (On [62,64,72,2,92,122]) (On [41,0,91,83,100,32]) := by
  apply finish (merge a9d0 a9d1)
  · decide +kernel
  · unfold Bit; decide +kernel

theorem ready9 : Twin.Defend (On [62,64,72,2,92,122]) (On [0,91,83,100,32]) := by
  refine ⟨41, by unfold Free On; decide +kernel, ?_⟩
  rw [put_on]; exact a9safe

end Cube5.TwinTables

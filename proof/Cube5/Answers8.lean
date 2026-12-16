import Cube5.Twin
import Cube5.Answers8Part0
import Cube5.Answers8Part1
import Cube5.Answers8Part2
import Cube5.Answers8Part3
import Cube5.Answers8Part4
import Cube5.Answers8Part5
import Cube5.Answers8Part6
import Cube5.Answers8Part7
import Cube5.Answers8Part8
import Cube5.Answers8Part9
import Cube5.Answers8Part10
import Cube5.Answers8Part11
import Cube5.Answers8Part12
import Cube5.Answers8Part13
import Cube5.Answers8Part14
import Cube5.Answers8Part15

namespace Cube5.TwinTables
open Packed
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem a8d0 : Branches [62,64,72,32,92,122] [124,0,91,83,100,2] (lineMask [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,86,87,88,89,90,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,123]) :=
  takePair 41 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,86,87,88,89,90,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,123] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,86,87,88,89,90,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,123]
    (pairJoin (pairJoin (pairJoin a8b0 (pairJoin a8b1 a8b2)) (pairJoin (pairJoin a8b3 a8b4) (pairJoin a8b5 a8b6))) (pairJoin (pairJoin (pairJoin a8b7 a8b8) (pairJoin a8b9 a8b10)) (pairJoin (pairJoin a8b11 a8b12) (pairJoin a8b13 a8b14)))) (by decide +kernel)

theorem a8d1 : Branches [62,64,72,32,92,122] [124,0,91,83,100,2] (lineMask [41]) :=
  takePair 33 [41] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,86,87,88,89,90,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,123]
    a8b15 (by decide +kernel)

theorem a8safe : Safe (On [62,64,72,32,92,122]) (On [124,0,91,83,100,2]) := by
  apply finish (merge a8d0 a8d1)
  · decide +kernel
  · unfold Bit; decide +kernel

theorem ready8 : Twin.Defend (On [62,64,72,32,92,122]) (On [0,91,83,100,2]) := by
  refine ⟨124, by unfold Free On; decide +kernel, ?_⟩
  rw [put_on]; exact a8safe

end Cube5.TwinTables

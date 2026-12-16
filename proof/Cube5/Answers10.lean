import Cube5.Twin
import Cube5.Answers10Part0
import Cube5.Answers10Part1
import Cube5.Answers10Part2
import Cube5.Answers10Part3
import Cube5.Answers10Part4
import Cube5.Answers10Part5
import Cube5.Answers10Part6
import Cube5.Answers10Part7
import Cube5.Answers10Part8
import Cube5.Answers10Part9
import Cube5.Answers10Part10
import Cube5.Answers10Part11
import Cube5.Answers10Part12
import Cube5.Answers10Part13
import Cube5.Answers10Part14

namespace Cube5.TwinTables
open Packed
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem a10d0 : Branches [62,64,72,22,42,102] [124,0,91,83,100,82] (lineMask [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,84,85,86,87,88,89,90,92,93,94,95,96,97,98,99,101,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123]) :=
  takePair 33 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,84,85,86,87,88,89,90,92,93,94,95,96,97,98,99,101,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123] [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,84,85,86,87,88,89,90,92,93,94,95,96,97,98,99,101,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123]
    (pairJoin (pairJoin (pairJoin a10b0 (pairJoin a10b1 a10b2)) (pairJoin (pairJoin a10b3 a10b4) (pairJoin a10b5 a10b6))) (pairJoin (pairJoin a10b7 (pairJoin a10b8 a10b9)) (pairJoin (pairJoin a10b10 a10b11) (pairJoin a10b12 a10b13)))) (by decide +kernel)

theorem a10d1 : Branches [62,64,72,22,42,102] [124,0,91,83,100,82] (lineMask [33]) :=
  takePair 41 [33] [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,84,85,86,87,88,89,90,92,93,94,95,96,97,98,99,101,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123]
    a10b14 (by decide +kernel)

theorem a10safe : Safe (On [62,64,72,22,42,102]) (On [124,0,91,83,100,82]) := by
  apply finish (merge a10d0 a10d1)
  · decide +kernel
  · unfold Bit; decide +kernel

theorem ready10 : Twin.Defend (On [62,64,72,22,42,102]) (On [0,91,83,100,82]) := by
  refine ⟨124, by unfold Free On; decide +kernel, ?_⟩
  rw [put_on]; exact a10safe

end Cube5.TwinTables

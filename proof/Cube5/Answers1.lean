import Cube5.Twin
import Cube5.Answers1Part0
import Cube5.Answers1Part1
import Cube5.Answers1Part2
import Cube5.Answers1Part3
import Cube5.Answers1Part4
import Cube5.Answers1Part5
import Cube5.Answers1Part6
import Cube5.Answers1Part7
import Cube5.Answers1Part8
import Cube5.Answers1Part9
import Cube5.Answers1Part10
import Cube5.Answers1Part11
import Cube5.Answers1Part12
import Cube5.Answers1Part13

namespace Cube5.TwinTables
open Packed
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem a1d0 : Branches [62,64,72,12,87,112] [24,0,91,83,100,37] (lineMask [1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,86,88,89,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,113,114,115,116,117,118,119,120,121,122,123]) :=
  takePair 124 [1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,86,88,89,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,113,114,115,116,117,118,119,120,121,122,123] [1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,86,88,89,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,113,114,115,116,117,118,119,120,121,122,123]
    (pairJoin (pairJoin (pairJoin a1b0 (pairJoin a1b1 a1b2)) (pairJoin a1b3 (pairJoin a1b4 a1b5))) (pairJoin (pairJoin a1b6 (pairJoin a1b7 a1b8)) (pairJoin (pairJoin a1b9 a1b10) (pairJoin a1b11 a1b12)))) (by decide +kernel)

theorem a1d1 : Branches [62,64,72,12,87,112] [24,0,91,83,100,37] (lineMask [124]) :=
  takePair 33 [124] [1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,86,88,89,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,113,114,115,116,117,118,119,120,121,122,123,124]
    a1b13 (by decide +kernel)

theorem a1safe : Safe (On [62,64,72,12,87,112]) (On [24,0,91,83,100,37]) := by
  apply finish (merge a1d0 a1d1)
  · decide +kernel
  · unfold Bit; decide +kernel

theorem ready1 : Twin.Defend (On [62,64,72,12,87,112]) (On [0,91,83,100,37]) := by
  refine ⟨24, by unfold Free On; decide +kernel, ?_⟩
  rw [put_on]; exact a1safe

end Cube5.TwinTables

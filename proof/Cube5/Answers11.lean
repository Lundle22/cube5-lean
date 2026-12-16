import Cube5.Twin
import Cube5.Answers11Part0
import Cube5.Answers11Part1
import Cube5.Answers11Part2
import Cube5.Answers11Part3
import Cube5.Answers11Part4
import Cube5.Answers11Part5
import Cube5.Answers11Part6
import Cube5.Answers11Part7
import Cube5.Answers11Part8
import Cube5.Answers11Part9
import Cube5.Answers11Part10
import Cube5.Answers11Part11
import Cube5.Answers11Part12
import Cube5.Answers11Part13
import Cube5.Answers11Part14
import Cube5.Answers11Part15

namespace Cube5.TwinTables
open Packed
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem a11d0 : Branches [62,64,72,38,86,110] [124,0,91,83,100,14] (lineMask [1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,36,37,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,87,88,89,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,111,112,113,114,115,116,117,118,119,120,121,122,123]) :=
  takePair 33 [1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,36,37,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,87,88,89,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,111,112,113,114,115,116,117,118,119,120,121,122,123] [1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,36,37,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,87,88,89,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,111,112,113,114,115,116,117,118,119,120,121,122,123]
    (pairJoin (pairJoin (pairJoin a11b0 (pairJoin a11b1 a11b2)) (pairJoin (pairJoin a11b3 a11b4) (pairJoin a11b5 a11b6))) (pairJoin (pairJoin (pairJoin a11b7 a11b8) (pairJoin a11b9 a11b10)) (pairJoin (pairJoin a11b11 a11b12) (pairJoin a11b13 a11b14)))) (by decide +kernel)

theorem a11d1 : Branches [62,64,72,38,86,110] [124,0,91,83,100,14] (lineMask [33]) :=
  takePair 41 [33] [1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,39,40,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,66,67,68,69,70,71,73,74,75,76,77,78,79,80,81,82,84,85,87,88,89,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,111,112,113,114,115,116,117,118,119,120,121,122,123]
    a11b15 (by decide +kernel)

theorem a11safe : Safe (On [62,64,72,38,86,110]) (On [124,0,91,83,100,14]) := by
  apply finish (merge a11d0 a11d1)
  · decide +kernel
  · unfold Bit; decide +kernel

theorem ready11 : Twin.Defend (On [62,64,72,38,86,110]) (On [0,91,83,100,14]) := by
  refine ⟨124, by unfold Free On; decide +kernel, ?_⟩
  rw [put_on]; exact a11safe

end Cube5.TwinTables

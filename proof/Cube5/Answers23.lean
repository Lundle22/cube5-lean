import Cube5.Twin
import Cube5.Answers23Part0
import Cube5.Answers23Part1
import Cube5.Answers23Part2
import Cube5.Answers23Part3
import Cube5.Answers23Part4
import Cube5.Answers23Part5
import Cube5.Answers23Part6
import Cube5.Answers23Part7
import Cube5.Answers23Part8
import Cube5.Answers23Part9
import Cube5.Answers23Part10
import Cube5.Answers23Part11
import Cube5.Answers23Part12
import Cube5.Answers23Part13
import Cube5.Answers23Part14
import Cube5.Answers23Part15
import Cube5.Answers23Part16
import Cube5.Answers23Part17
import Cube5.Answers23Part18
import Cube5.Answers23Part19
import Cube5.Answers23Part20
import Cube5.Answers23Part21
import Cube5.Answers23Part22
import Cube5.Answers23Part23
import Cube5.Answers23Part24
import Cube5.Answers23Part25
import Cube5.Answers23Part26
import Cube5.Answers23Part27
import Cube5.Answers23Part28

namespace Cube5.TwinTables
open Packed
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem a23d0 : Branches [62,64,72,54,66,70] [124,0,91,83,100,58] (lineMask [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,55,56,57,59,60,61,63,65,67,68,69,71,73,74,75,76,77,78,79,80,81,82,84,85,86,87,88,89,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123]) :=
  takePair 33 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,55,56,57,59,60,61,63,65,67,68,69,71,73,74,75,76,77,78,79,80,81,82,84,85,86,87,88,89,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123] [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,55,56,57,59,60,61,63,65,67,68,69,71,73,74,75,76,77,78,79,80,81,82,84,85,86,87,88,89,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123]
    (pairJoin (pairJoin (pairJoin (pairJoin a23b0 (pairJoin a23b1 a23b2)) (pairJoin a23b3 (pairJoin a23b4 a23b5))) (pairJoin (pairJoin a23b6 (pairJoin a23b7 a23b8)) (pairJoin a23b9 (pairJoin a23b10 a23b11)))) (pairJoin (pairJoin (pairJoin a23b12 (pairJoin a23b13 a23b14)) (pairJoin a23b15 (pairJoin a23b16 a23b17))) (pairJoin (pairJoin a23b18 (pairJoin a23b19 a23b20)) (pairJoin (pairJoin a23b21 a23b22) (pairJoin a23b23 a23b24))))) (by decide +kernel)

theorem a23d1 : Branches [62,64,72,54,66,70] [124,0,91,83,100,58] (lineMask [33]) :=
  takePair 41 [33] [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,42,43,44,45,46,47,48,49,50,51,52,53,55,56,57,59,60,61,63,65,67,68,69,71,73,74,75,76,77,78,79,80,81,82,84,85,86,87,88,89,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123]
    (pairJoin (pairJoin a23b25 a23b26) (pairJoin a23b27 a23b28)) (by decide +kernel)

theorem a23safe : Safe (On [62,64,72,54,66,70]) (On [124,0,91,83,100,58]) := by
  apply finish (merge a23d0 a23d1)
  · decide +kernel
  · unfold Bit; decide +kernel

theorem ready23 : Twin.Defend (On [62,64,72,54,66,70]) (On [0,91,83,100,58]) := by
  refine ⟨124, by unfold Free On; decide +kernel, ?_⟩
  rw [put_on]; exact a23safe

end Cube5.TwinTables

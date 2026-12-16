import Cube5.Twin
import Cube5.Answers14Part0
import Cube5.Answers14Part1
import Cube5.Answers14Part2
import Cube5.Answers14Part3
import Cube5.Answers14Part4
import Cube5.Answers14Part5
import Cube5.Answers14Part6
import Cube5.Answers14Part7
import Cube5.Answers14Part8
import Cube5.Answers14Part9
import Cube5.Answers14Part10
import Cube5.Answers14Part11
import Cube5.Answers14Part12
import Cube5.Answers14Part13
import Cube5.Answers14Part14
import Cube5.Answers14Part15
import Cube5.Answers14Part16
import Cube5.Answers14Part17
import Cube5.Answers14Part18
import Cube5.Answers14Part19
import Cube5.Answers14Part20
import Cube5.Answers14Part21
import Cube5.Answers14Part22
import Cube5.Answers14Part23
import Cube5.Answers14Part24

namespace Cube5.TwinTables
open Packed
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem a14d0 : Branches [62,64,72,54,59,69] [4,0,91,83,100,74] (lineMask [1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,55,56,57,58,60,61,63,65,66,67,68,70,71,73,75,76,77,78,79,80,81,82,84,85,86,87,88,89,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124]) :=
  takePair 33 [1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,55,56,57,58,60,61,63,65,66,67,68,70,71,73,75,76,77,78,79,80,81,82,84,85,86,87,88,89,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124] [1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,55,56,57,58,60,61,63,65,66,67,68,70,71,73,75,76,77,78,79,80,81,82,84,85,86,87,88,89,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124]
    (pairJoin (pairJoin (pairJoin (pairJoin a14b0 a14b1) (pairJoin a14b2 (pairJoin a14b3 a14b4))) (pairJoin (pairJoin a14b5 (pairJoin a14b6 a14b7)) (pairJoin a14b8 (pairJoin a14b9 a14b10)))) (pairJoin (pairJoin (pairJoin a14b11 (pairJoin a14b12 a14b13)) (pairJoin a14b14 (pairJoin a14b15 a14b16))) (pairJoin (pairJoin a14b17 (pairJoin a14b18 a14b19)) (pairJoin a14b20 (pairJoin a14b21 a14b22))))) (by decide +kernel)

theorem a14d1 : Branches [62,64,72,54,59,69] [4,0,91,83,100,74] (lineMask [33]) :=
  takePair 41 [33] [1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,42,43,44,45,46,47,48,49,50,51,52,53,55,56,57,58,60,61,63,65,66,67,68,70,71,73,75,76,77,78,79,80,81,82,84,85,86,87,88,89,90,92,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124]
    (pairJoin a14b23 a14b24) (by decide +kernel)

theorem a14safe : Safe (On [62,64,72,54,59,69]) (On [4,0,91,83,100,74]) := by
  apply finish (merge a14d0 a14d1)
  · decide +kernel
  · unfold Bit; decide +kernel

theorem ready14 : Twin.Defend (On [62,64,72,54,59,69]) (On [0,91,83,100,74]) := by
  refine ⟨4, by unfold Free On; decide +kernel, ?_⟩
  rw [put_on]; exact a14safe

end Cube5.TwinTables

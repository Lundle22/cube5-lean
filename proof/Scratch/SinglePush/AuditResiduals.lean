import Cube5.CenterPushChainCases
import Cube5.SPushMFResidual
import Lean
open Cube5 Lean
set_option maxRecDepth 8000
set_option maxHeartbeats 0
theorem allResiduals :
  Delay.Answer (On [51, 52, 54, 56, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [45, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 60, 68, 72, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 60, 67, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 56, 64, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 51, 52, 56, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [20, 45, 54, 58, 120, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [32, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [10, 11, 12, 36, 38, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 56, 58, 61, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 54, 56, 60, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [28, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 52, 54, 56, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 54, 55, 56, 66, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [20, 45, 54, 58, 95, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 52, 54, 56, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [55, 56, 57, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 57, 60, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [56, 58, 64, 65, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 57, 63, 66, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [21, 36, 38, 86, 88, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 54, 55, 56, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 52, 53, 58, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [11, 14, 36, 38, 61, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [4, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [36, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [36, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [30, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [21, 56, 58, 61, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 51, 53, 56, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 54, 59, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [55, 56, 57, 66, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 68, 70, 101, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 56, 57, 66, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [36, 38, 48, 86, 88, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 56, 59, 66, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 58, 60, 72, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [10, 14, 35, 38, 60, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 53, 54, 56, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [55, 56, 60, 65, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 60, 70, 72, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 58, 60, 65, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 56, 57, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [52, 53, 54, 56, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [53, 54, 56, 60, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 51, 52, 58, 66, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [10, 13, 14, 36, 38, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [44, 56, 57, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [22, 40, 41, 43, 82, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [25, 50, 58, 66, 74, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [10, 14, 35, 36, 60, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 68, 70, 105, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 56, 65, 66, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 68, 70, 71, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [22, 32, 40, 92, 102, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 51, 52, 58, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [5, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [5, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [26, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [7, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [6, 56, 58, 63, 66, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [55, 56, 59, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [10, 12, 14, 36, 38, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [53, 54, 56, 63, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [1, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 54, 55, 58, 65, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 57, 59, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 59, 60, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 56, 60, 66, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [35, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [35, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [29, 50, 58, 66, 74, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [52, 56, 64, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 57, 60, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [8, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 52, 53, 58, 66, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [55, 56, 59, 66, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [56, 57, 60, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 56, 60, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [32, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [55, 56, 60, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [1, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 54, 56, 60, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [56, 59, 60, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 63, 67, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 60, 61, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 52, 53, 58, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 55, 58, 60, 66, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 52, 53, 56, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [20, 45, 54, 66, 120, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [18, 56, 58, 61, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 52, 56, 58, 66, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [22, 40, 41, 43, 102, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [52, 54, 56, 60, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 68, 70, 120, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 60, 65, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [12, 13, 14, 36, 38, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 54, 58, 60, 65, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [40, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [53, 54, 56, 64, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [31, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [56, 57, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 68, 70, 106, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 52, 54, 56, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [45, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 60, 68, 72, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [52, 54, 56, 57, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 60, 67, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 56, 64, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 51, 52, 56, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [10, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [32, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [10, 11, 12, 36, 38, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 51, 53, 58, 66, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [40, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 54, 56, 60, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [28, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 52, 54, 56, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 54, 55, 56, 66, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [52, 54, 56, 61, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [55, 56, 57, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 57, 60, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [56, 58, 64, 65, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [6, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 57, 63, 66, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [21, 36, 38, 86, 88, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 54, 55, 56, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [6, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [52, 54, 56, 58, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [56, 58, 66, 68, 120, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [4, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 60, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [36, 38, 72, 86, 88, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [4, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [36, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [36, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [56, 57, 61, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [30, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [53, 56, 58, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [55, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [53, 54, 56, 58, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [56, 58, 60, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [21, 56, 58, 61, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [45, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 51, 53, 56, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 52, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [53, 54, 56, 57, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [37, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 54, 59, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 57, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [36, 38, 45, 86, 88, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 54, 56, 59, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 68, 70, 101, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [30, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [22, 36, 38, 86, 88, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [12, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [7, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [41, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 57, 63, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [36, 38, 48, 86, 88, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 56, 59, 66, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [20, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 58, 60, 72, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 51, 53, 58, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [56, 57, 59, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [56, 57, 58, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 53, 54, 56, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [25, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [12, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 60, 70, 72, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [52, 53, 54, 56, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 56, 60, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [53, 54, 56, 60, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [10, 13, 14, 36, 38, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [44, 56, 57, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [56, 58, 65, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [25, 50, 58, 66, 74, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [27, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 56, 58, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [10, 14, 35, 36, 60, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [56, 58, 61, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 68, 70, 105, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 68, 70, 108, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 56, 68, 71, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [53, 54, 56, 61, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [20, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [10, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 56, 65, 66, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 56, 58, 65, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [52, 56, 61, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 68, 70, 71, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [20, 36, 38, 86, 88, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [5, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [26, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [5, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 56, 57, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [56, 57, 63, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 54, 56, 57, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [26, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [55, 56, 57, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [7, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 54, 56, 58, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [28, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [6, 56, 58, 63, 66, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [55, 56, 59, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [10, 12, 14, 36, 38, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [55, 56, 58, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [53, 54, 56, 63, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [1, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [53, 56, 57, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 59, 60, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [52, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 56, 60, 66, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [35, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [27, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [56, 58, 60, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [52, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [35, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [29, 50, 58, 66, 74, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [36, 38, 46, 86, 88, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [29, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 57, 60, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 68, 70, 110, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [8, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 56, 58, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [56, 57, 60, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 55, 56, 60, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [36, 38, 70, 86, 88, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [32, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 68, 70, 102, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [14, 36, 72, 88, 110, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [37, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [1, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 54, 56, 60, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 53, 54, 56, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [29, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [56, 59, 60, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 63, 67, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [53, 54, 56, 59, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 60, 61, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 57, 61, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 57, 59, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [21, 41, 60, 63, 81, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [41, 56, 58, 66, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [52, 56, 58, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [18, 56, 58, 61, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [50, 52, 56, 58, 66, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [31, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [52, 54, 56, 60, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 58, 60, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 57, 58, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [25, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 58, 65, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 56, 59, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 58, 61, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 68, 70, 120, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 68, 70, 100, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 60, 65, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [12, 13, 14, 36, 38, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [51, 56, 58, 61, 68, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [8, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [40, 54, 56, 68, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [53, 54, 56, 64, 70, 62]) (On [0,24,33,91,104]) ∧
  Delay.Answer (On [54, 56, 65, 68, 71, 62]) (On [0,24,33,91,104]) :=
  ⟨Cube5.MainForcedOff.tail003,
  Cube5.MainForcedOff.tail004,
  Cube5.MainForcedOff.tail005,
  Cube5.MainForcedOff.tail007,
  Cube5.MainForcedOff.tail008,
  Cube5.MainForcedOff.tail009,
  Cube5.MainForcedOff.tail011,
  Cube5.MainForcedOff.tail012,
  Cube5.MainForcedOff.tail013,
  Cube5.MainForcedOff.tail014,
  Cube5.MainForcedOff.tail017,
  Cube5.MainForcedOff.tail018,
  Cube5.MainForcedOff.tail019,
  Cube5.MainForcedOff.tail020,
  Cube5.MainForcedOff.tail021,
  Cube5.MainForcedOff.tail023,
  Cube5.MainForcedOff.tail024,
  Cube5.MainForcedOff.tail025,
  Cube5.MainForcedOff.tail026,
  Cube5.MainForcedOff.tail028,
  Cube5.MainForcedOff.tail029,
  Cube5.MainForcedOff.tail030,
  Cube5.MainForcedOff.tail033,
  Cube5.MainForcedOff.tail034,
  Cube5.MainForcedOff.tail039,
  Cube5.MainForcedOff.tail040,
  Cube5.MainForcedOff.tail041,
  Cube5.MainForcedOff.tail043,
  Cube5.MainForcedOff.tail048,
  Cube5.MainForcedOff.tail050,
  Cube5.MainForcedOff.tail054,
  Cube5.MainForcedOff.tail055,
  Cube5.MainForcedOff.tail059,
  Cube5.MainForcedOff.tail060,
  Cube5.MainForcedOff.tail067,
  Cube5.MainForcedOff.tail068,
  Cube5.MainForcedOff.tail070,
  Cube5.MainForcedOff.tail075,
  Cube5.MainForcedOff.tail076,
  Cube5.MainForcedOff.tail078,
  Cube5.MainForcedOff.tail080,
  Cube5.MainForcedOff.tail081,
  Cube5.MainForcedOff.tail082,
  Cube5.MainForcedOff.tail083,
  Cube5.MainForcedOff.tail085,
  Cube5.MainForcedOff.tail086,
  Cube5.MainForcedOff.tail087,
  Cube5.MainForcedOff.tail088,
  Cube5.MainForcedOff.tail089,
  Cube5.MainForcedOff.tail091,
  Cube5.MainForcedOff.tail094,
  Cube5.MainForcedOff.tail096,
  Cube5.MainForcedOff.tail102,
  Cube5.MainForcedOff.tail105,
  Cube5.MainForcedOff.tail106,
  Cube5.MainForcedOff.tail107,
  Cube5.MainForcedOff.tail109,
  Cube5.MainForcedOff.tail111,
  Cube5.MainForcedOff.tail115,
  Cube5.MainForcedOff.tail117,
  Cube5.MainForcedOff.tail120,
  Cube5.MainForcedOff.tail121,
  Cube5.MainForcedOff.tail122,
  Cube5.MainForcedOff.tail124,
  Cube5.MainForcedOff.tail125,
  Cube5.MainForcedOff.tail126,
  Cube5.MainForcedOff.tail128,
  Cube5.MainForcedOff.tail129,
  Cube5.MainForcedOff.tail131,
  Cube5.MainForcedOff.tail132,
  Cube5.MainForcedOff.tail136,
  Cube5.MainForcedOff.tail137,
  Cube5.MainForcedOff.tail139,
  Cube5.MainForcedOff.tail141,
  Cube5.MainForcedOff.tail143,
  Cube5.MainForcedOff.tail145,
  Cube5.MainForcedOff.tail146,
  Cube5.MainForcedOff.tail148,
  Cube5.MainForcedOff.tail149,
  Cube5.MainForcedOff.tail151,
  Cube5.MainForcedOff.tail153,
  Cube5.MainForcedOff.tail156,
  Cube5.MainForcedOff.tail157,
  Cube5.MainForcedOff.tail160,
  Cube5.MainForcedOff.tail161,
  Cube5.MainForcedOff.tail164,
  Cube5.MainForcedOff.tail165,
  Cube5.MainForcedOff.tail169,
  Cube5.MainForcedOff.tail170,
  Cube5.MainForcedOff.tail172,
  Cube5.MainForcedOff.tail174,
  Cube5.MainForcedOff.tail175,
  Cube5.MainForcedOff.tail176,
  Cube5.MainForcedOff.tail178,
  Cube5.MainForcedOff.tail185,
  Cube5.MainForcedOff.tail187,
  Cube5.MainForcedOff.tail188,
  Cube5.MainForcedOff.tail189,
  Cube5.MainForcedOff.tail192,
  Cube5.MainForcedOff.tail193,
  Cube5.Once.Checked.row31_56_58_66_68,
  Cube5.Once.Checked.row56_57_58_66_68,
  Cube5.Once.Checked.row54_56_68_70_106,
  Cube5.Once.Checked.row51_52_54_56_70,
  Cube5.Once.Checked.row45_54_56_68_70,
  Cube5.Once.Checked.row54_56_60_68_72,
  Cube5.Once.Checked.row52_54_56_57_68,
  Cube5.Once.Checked.row54_56_60_67_70,
  Cube5.Once.Checked.row54_55_56_64_70,
  Cube5.Once.Checked.row50_51_52_56_70,
  Cube5.Once.Checked.row10_56_58_66_68,
  Cube5.Once.Checked.row32_56_58_66_68,
  Cube5.Once.Checked.row10_11_12_36_38,
  Cube5.Once.Checked.row50_51_53_58_66,
  Cube5.Once.Checked.row40_56_58_66_68,
  Cube5.Once.Checked.row51_54_56_60_68,
  Cube5.Once.Checked.row28_56_58_66_68,
  Cube5.Once.Checked.row50_52_54_56_70,
  Cube5.Once.Checked.row50_54_55_56_66,
  Cube5.Once.Checked.row52_54_56_61_68,
  Cube5.Once.Checked.row55_56_57_68_70,
  Cube5.Once.Checked.row54_56_57_60_68,
  Cube5.Once.Checked.row56_58_64_65_68,
  Cube5.Once.Checked.row6_54_56_68_70,
  Cube5.Once.Checked.row54_56_57_63_66,
  Cube5.Once.Checked.row21_36_38_86_88,
  Cube5.Once.Checked.row50_54_55_56_70,
  Cube5.Once.Checked.row6_56_58_66_68,
  Cube5.Once.Checked.row52_54_56_58_68,
  Cube5.Once.Checked.row56_58_66_68_120,
  Cube5.Once.Checked.row4_54_56_68_70,
  Cube5.Once.Checked.row54_56_60_68_70,
  Cube5.Once.Checked.row36_38_72_86_88,
  Cube5.Once.Checked.row4_56_58_66_68,
  Cube5.Once.Checked.row36_54_56_68_70,
  Cube5.Once.Checked.row36_56_58_66_68,
  Cube5.Once.Checked.row56_57_61_68_70,
  Cube5.Once.Checked.row30_56_58_66_68,
  Cube5.Once.Checked.row53_56_58_68_70,
  Cube5.Once.Checked.row55_56_58_66_68,
  Cube5.Once.Checked.row53_54_56_58_68,
  Cube5.Once.Checked.row56_58_60_68_70,
  Cube5.Once.Checked.row21_56_58_61_68,
  Cube5.Once.Checked.row45_56_58_66_68,
  Cube5.Once.Checked.row50_51_53_56_70,
  Cube5.Once.Checked.row51_52_56_68_70,
  Cube5.Once.Checked.row53_54_56_57_68,
  Cube5.Once.Checked.row37_54_56_68_70,
  Cube5.Once.Checked.row51_54_59_68_70,
  Cube5.Once.Checked.row54_56_57_68_70,
  Cube5.Once.Checked.row36_38_45_86_88,
  Cube5.Once.Checked.row51_54_56_59_68,
  Cube5.Once.Checked.row54_56_68_70_101,
  Cube5.Once.Checked.row30_54_56_68_70,
  Cube5.Once.Checked.row22_36_38_86_88,
  Cube5.Once.Checked.row12_54_56_68_70,
  Cube5.Once.Checked.row7_56_58_66_68,
  Cube5.Once.Checked.row41_54_56_68_70,
  Cube5.Once.Checked.row54_56_57_63_68,
  Cube5.Once.Checked.row36_38_48_86_88,
  Cube5.Once.Checked.row50_56_59_66_70,
  Cube5.Once.Checked.row20_54_56_68_70,
  Cube5.Once.Checked.row54_56_58_60_72,
  Cube5.Once.Checked.row50_51_53_58_70,
  Cube5.Once.Checked.row56_57_59_68_70,
  Cube5.Once.Checked.row51_54_56_68_70,
  Cube5.Once.Checked.row56_57_58_68_70,
  Cube5.Once.Checked.row50_53_54_56_70,
  Cube5.Once.Checked.row25_56_58_66_68,
  Cube5.Once.Checked.row12_56_58_66_68,
  Cube5.Once.Checked.row54_56_60_70_72,
  Cube5.Once.Checked.row52_53_54_56_70,
  Cube5.Once.Checked.row54_55_56_60_68,
  Cube5.Once.Checked.row53_54_56_60_70,
  Cube5.Once.Checked.row10_13_14_36_38,
  Cube5.Once.Checked.row44_56_57_66_68,
  Cube5.Once.Checked.row56_58_65_68_70,
  Cube5.Once.Checked.row25_50_58_66_74,
  Cube5.Once.Checked.row27_56_58_66_68,
  Cube5.Once.Checked.row54_55_56_58_68,
  Cube5.Once.Checked.row10_14_35_36_60,
  Cube5.Once.Checked.row56_58_61_68_70,
  Cube5.Once.Checked.row54_56_68_70_105,
  Cube5.Once.Checked.row54_56_68_70_108,
  Cube5.Once.Checked.row54_55_56_68_71,
  Cube5.Once.Checked.row53_54_56_61_68,
  Cube5.Once.Checked.row20_56_58_66_68,
  Cube5.Once.Checked.row10_54_56_68_70,
  Cube5.Once.Checked.row54_55_56_65_66,
  Cube5.Once.Checked.row51_56_58_65_68,
  Cube5.Once.Checked.row52_56_61_68_70,
  Cube5.Once.Checked.row54_55_68_70_71,
  Cube5.Once.Checked.row20_36_38_86_88,
  Cube5.Once.Checked.row5_54_56_68_70,
  Cube5.Once.Checked.row26_56_58_66_68,
  Cube5.Once.Checked.row5_56_58_66_68,
  Cube5.Once.Checked.row54_55_56_57_68,
  Cube5.Once.Checked.row56_57_63_68_70,
  Cube5.Once.Checked.row51_54_56_57_68,
  Cube5.Once.Checked.row26_54_56_68_70,
  Cube5.Once.Checked.row55_56_57_66_68,
  Cube5.Once.Checked.row7_54_56_68_70,
  Cube5.Once.Checked.row51_54_56_58_68,
  Cube5.Once.Checked.row28_54_56_68_70,
  Cube5.Once.Checked.row6_56_58_63_66,
  Cube5.Once.Checked.row55_56_59_66_68,
  Cube5.Once.Checked.row10_12_14_36_38,
  Cube5.Once.Checked.row55_56_58_68_70,
  Cube5.Once.Checked.row53_54_56_63_70,
  Cube5.Once.Checked.row1_54_56_68_70,
  Cube5.Once.Checked.row53_56_57_68_70,
  Cube5.Once.Checked.row54_56_59_60_70,
  Cube5.Once.Checked.row52_56_58_66_68,
  Cube5.Once.Checked.row54_55_56_60_66,
  Cube5.Once.Checked.row35_56_58_66_68,
  Cube5.Once.Checked.row27_54_56_68_70,
  Cube5.Once.Checked.row56_58_60_66_68,
  Cube5.Once.Checked.row52_54_56_68_70,
  Cube5.Once.Checked.row35_54_56_68_70,
  Cube5.Once.Checked.row29_50_58_66_74,
  Cube5.Once.Checked.row36_38_46_86_88,
  Cube5.Once.Checked.row29_56_58_66_68,
  Cube5.Once.Checked.row54_56_57_60_70,
  Cube5.Once.Checked.row54_56_68_70_110,
  Cube5.Once.Checked.row8_56_58_66_68,
  Cube5.Once.Checked.row54_55_56_68_70,
  Cube5.Once.Checked.row51_56_58_68_70,
  Cube5.Once.Checked.row56_57_60_68_70,
  Cube5.Once.Checked.row54_55_56_60_70,
  Cube5.Once.Checked.row36_38_70_86_88,
  Cube5.Once.Checked.row32_54_56_68_70,
  Cube5.Once.Checked.row54_56_68_70_102,
  Cube5.Once.Checked.row14_36_72_88_110,
  Cube5.Once.Checked.row37_56_58_66_68,
  Cube5.Once.Checked.row1_56_58_66_68,
  Cube5.Once.Checked.row50_54_56_60_70,
  Cube5.Once.Checked.row51_53_54_56_68,
  Cube5.Once.Checked.row29_54_56_68_70,
  Cube5.Once.Checked.row56_59_60_66_68,
  Cube5.Once.Checked.row54_56_63_67_70,
  Cube5.Once.Checked.row51_56_58_66_68,
  Cube5.Once.Checked.row53_54_56_59_68,
  Cube5.Once.Checked.row54_56_60_61_68,
  Cube5.Once.Checked.row54_56_57_61_68,
  Cube5.Once.Checked.row54_56_57_59_68,
  Cube5.Once.Checked.row21_41_60_63_81,
  Cube5.Once.Checked.row41_56_58_66_68,
  Cube5.Once.Checked.row52_56_58_68_70,
  Cube5.Once.Checked.row18_56_58_61_68,
  Cube5.Once.Checked.row50_52_56_58_66,
  Cube5.Once.Checked.row31_54_56_68_70,
  Cube5.Once.Checked.row52_54_56_60_70,
  Cube5.Once.Checked.row54_56_58_60_68,
  Cube5.Once.Checked.row54_56_57_58_68,
  Cube5.Once.Checked.row25_54_56_68_70,
  Cube5.Once.Checked.row54_56_58_65_68,
  Cube5.Once.Checked.row51_56_59_68_70,
  Cube5.Once.Checked.row54_56_58_61_68,
  Cube5.Once.Checked.row54_56_68_70_120,
  Cube5.Once.Checked.row54_56_68_70_100,
  Cube5.Once.Checked.row54_56_60_65_70,
  Cube5.Once.Checked.row12_13_14_36_38,
  Cube5.Once.Checked.row51_56_58_61_68,
  Cube5.Once.Checked.row8_54_56_68_70,
  Cube5.Once.Checked.row40_54_56_68_70,
  Cube5.Once.Checked.row53_54_56_64_70,
  Cube5.Once.Checked.row54_56_65_68_71⟩
#print axioms allResiduals

run_cmd do
  let env ← getEnv
  let mut n := 0
  for (name, info) in env.constants.toList do
    if (`Cube5).isPrefixOf name && info.isAxiom then
      if n < 38 then logInfo m!"{name} : {info.type}"
      n := n + 1
  logInfo m!"count: {n}"
  if n > 0 then throwError "unexpected axioms in Cube5 modules"



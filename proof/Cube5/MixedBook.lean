import Cube5.TriRoll
import Cube5.MixedChunk0
import Cube5.MixedChunk1
import Cube5.MixedChunk2

namespace Cube5.Mixed
open TriGrid Packed
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def maskAll : Nat := (bits0 ||| (bits1 ||| bits2))
theorem direct : Book [124,93] [33,31,0,62] maskAll :=
  (TriGrid.join check0 (TriGrid.join check1 check2))

theorem regular {r : Cell} (off : r ∉ [124,93,33,31,0,62,1,22,91]) :
    ∃ z, z ∉ [r,22,1,124,93] ∧ z ∉ [33,31,0,62] ∧
      Safe (On [r,22,1,124,93]) (On (z :: [33,31,0,62])) := by
  apply direct 1 22 r
  have done : (finished [124,93,33,31,0,62,91] maskAll).testBit (index 1 22 0) = true := by
    decide +kernel
  apply finished_bit done (by decide)
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off ⊢
  · exact ⟨off.1,off.2.1,off.2.2.1,off.2.2.2.1,off.2.2.2.2.1,off.2.2.2.2.2.1,off.2.2.2.2.2.2.2.2⟩
  · exact off.2.2.2.2.2.2.1
  · exact off.2.2.2.2.2.2.2.1

end Cube5.Mixed

import Cube5.NetStampTripleFall
noncomputable section
namespace Cube5.MainTriples
open NetStamp Triple Book
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 20000
def ss1_1 : List Strip := [⟨(plane% 39297168607075111446397799366656),0,80⟩,⟨(plane% 1257509396597550454036401592729600),0,60⟩,⟨(plane% 40240300691121614564067748079468544),0,40⟩,⟨(plane% 1287689622115891666050167939583180800),0,20⟩,⟨(plane% 41206067907708533313605374066661785631),0,0⟩,⟨(plane% 1228036520114795366335075320800),20,0⟩,⟨(plane% 36598340276324610898944),40,0⟩,⟨(plane% 1090715535769600),60,0⟩,⟨(plane% 32505856),80,0⟩]
theorem passes1_1 : Works (act [.swapYZ]) ss1_1 := by unfold Works; decide +kernel
theorem keep1_1 : (∀ p : Cell, act [.swapYZ] p ∈ ([2,32,62,122] : List Cell) ↔ p ∈ [2,32,62,122]) ∧ (∀ p : Cell, act [.swapYZ] p ∈ ([92,0,24,33,91,104] : List Cell) ↔ p ∈ [92,0,24,33,91,104]) := by decide +kernel
end Cube5.MainTriples

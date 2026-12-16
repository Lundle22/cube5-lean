import Cube5.NetStampTripleFall
noncomputable section
namespace Cube5.MainTriples
open NetStamp Triple Book
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 20000
def ss5_1 : List Strip := [⟨(plane% 21267648566383972970042108141388169216),0,24⟩,⟨(plane% 11298438300891485640334869950112464896),0,18⟩,⟨(plane% 5669988338498852168770991721288056832),0,12⟩,⟨(plane% 2835643206376085751529357008963772928),0,6⟩,⟨(plane% 1417841885598250990362924165366878480),0,0⟩,⟨(plane% 44306925099626339867646203265058952),6,0⟩,⟨(plane% 1384274496703821330266355400705092),12,0⟩,⟨(plane% 43100121692243521272029380608034),18,0⟩,⟨(plane% 1267650638007162390353805312001),24,0⟩]
theorem passes5_1 : Works (act [.flipX,.flipY,.swapXY]) ss5_1 := by unfold Works; decide +kernel
theorem keep5_1 : (∀ p : Cell, act [.flipX,.flipY,.swapXY] p ∈ ([12,37,62,112] : List Cell) ↔ p ∈ [12,37,62,112]) ∧ (∀ p : Cell, act [.flipX,.flipY,.swapXY] p ∈ ([87,0,24,33,91,104] : List Cell) ↔ p ∈ [87,0,24,33,91,104]) := by decide +kernel
end Cube5.MainTriples

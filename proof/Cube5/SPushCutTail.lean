import Cube5.SPushCutTail480
import Cube5.SPushCutTail505
import Cube5.SPushCutTail536
import Cube5.SPushCutTail571
import Cube5.SPushCutTail606
import Cube5.SPushCutTail641
import Cube5.SPushCutTail676
import Cube5.SPushCutTail711

noncomputable section
namespace Cube5.SPushCut.Tail
def Needed := (((Tail480.Needs ∧ Tail505.Needs) ∧ (Tail536.Needs ∧ Tail571.Needs)) ∧ ((Tail606.Needs ∧ Tail641.Needs) ∧ (Tail676.Needs ∧ Tail711.Needs)))
theorem reduce (given : Needed) : Removes Tail480.m480 Tail711.m712 := (compose (compose (compose (Tail480.applyAll given.1.1.1) (Tail505.applyAll given.1.1.2)) (compose (Tail536.applyAll given.1.2.1) (Tail571.applyAll given.1.2.2))) (compose (compose (Tail606.applyAll given.2.1.1) (Tail641.applyAll given.2.1.2)) (compose (Tail676.applyAll given.2.2.1) (Tail711.applyAll given.2.2.2))))
theorem done : Removes Tail480.m480 Tail711.m712 := reduce (by repeat first | constructor | trivial)
end Cube5.SPushCut.Tail
#print axioms Cube5.SPushCut.Tail.done

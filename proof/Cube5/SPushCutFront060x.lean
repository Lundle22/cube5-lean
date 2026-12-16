import Cube5.SPushCutFront060x060
import Cube5.SPushCutFront060x062
import Cube5.SPushCutFront060x064
import Cube5.SPushCutFront060x066
import Cube5.SPushCutFront060x068
import Cube5.SPushCutFront060x070
import Cube5.SPushCutFront060x072
import Cube5.SPushCutFront060x074
import Cube5.SPushCutFront060x076
import Cube5.SPushCutFront060x078
import Cube5.SPushCutFront060x081
import Cube5.SPushCutFront060x083
import Cube5.SPushCutFront060x086
import Cube5.SPushCutFront060x088

noncomputable section
namespace Cube5.SPushCut.Front060x
def Needed := (((Front060x060.Needs ∧ (Front060x062.Needs ∧ Front060x064.Needs)) ∧ ((Front060x066.Needs ∧ Front060x068.Needs) ∧ (Front060x070.Needs ∧ Front060x072.Needs))) ∧ ((Front060x074.Needs ∧ (Front060x076.Needs ∧ Front060x078.Needs)) ∧ ((Front060x081.Needs ∧ Front060x083.Needs) ∧ (Front060x086.Needs ∧ Front060x088.Needs))))
theorem reduce (given : Needed) : Removes Front060x060.m60 Front060x088.m90 := (compose (compose (compose (Front060x060.applyAll given.1.1.1) (compose (Front060x062.applyAll given.1.1.2.1) (Front060x064.applyAll given.1.1.2.2))) (compose (compose (Front060x066.applyAll given.1.2.1.1) (Front060x068.applyAll given.1.2.1.2)) (compose (Front060x070.applyAll given.1.2.2.1) (Front060x072.applyAll given.1.2.2.2)))) (compose (compose (Front060x074.applyAll given.2.1.1) (compose (Front060x076.applyAll given.2.1.2.1) (Front060x078.applyAll given.2.1.2.2))) (compose (compose (Front060x081.applyAll given.2.2.1.1) (Front060x083.applyAll given.2.2.1.2)) (compose (Front060x086.applyAll given.2.2.2.1) (Front060x088.applyAll given.2.2.2.2)))))
end Cube5.SPushCut.Front060x
#print axioms Cube5.SPushCut.Front060x.reduce

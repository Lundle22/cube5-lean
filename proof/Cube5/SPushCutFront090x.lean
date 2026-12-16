import Cube5.SPushCutFront090x090
import Cube5.SPushCutFront090x092
import Cube5.SPushCutFront090x094
import Cube5.SPushCutFront090x097
import Cube5.SPushCutFront090x099
import Cube5.SPushCutFront090x101
import Cube5.SPushCutFront090x104
import Cube5.SPushCutFront090x107
import Cube5.SPushCutFront090x110
import Cube5.SPushCutFront090x113
import Cube5.SPushCutFront090x117
import Cube5.SPushCutFront090x119

noncomputable section
namespace Cube5.SPushCut.Front090x
def Needed := (((Front090x090.Needs ∧ (Front090x092.Needs ∧ Front090x094.Needs)) ∧ (Front090x097.Needs ∧ (Front090x099.Needs ∧ Front090x101.Needs))) ∧ ((Front090x104.Needs ∧ (Front090x107.Needs ∧ Front090x110.Needs)) ∧ (Front090x113.Needs ∧ (Front090x117.Needs ∧ Front090x119.Needs))))
theorem reduce (given : Needed) : Removes Front090x090.m90 Front090x119.m120 := (compose (compose (compose (Front090x090.applyAll given.1.1.1) (compose (Front090x092.applyAll given.1.1.2.1) (Front090x094.applyAll given.1.1.2.2))) (compose (Front090x097.applyAll given.1.2.1) (compose (Front090x099.applyAll given.1.2.2.1) (Front090x101.applyAll given.1.2.2.2)))) (compose (compose (Front090x104.applyAll given.2.1.1) (compose (Front090x107.applyAll given.2.1.2.1) (Front090x110.applyAll given.2.1.2.2))) (compose (Front090x113.applyAll given.2.2.1) (compose (Front090x117.applyAll given.2.2.2.1) (Front090x119.applyAll given.2.2.2.2)))))
end Cube5.SPushCut.Front090x
#print axioms Cube5.SPushCut.Front090x.reduce

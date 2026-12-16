import Cube5.SPushCutFront000x000
import Cube5.SPushCutFront000x001
import Cube5.SPushCutFront000x002
import Cube5.SPushCutFront000x003
import Cube5.SPushCutFront000x004
import Cube5.SPushCutFront000x005
import Cube5.SPushCutFront000x006
import Cube5.SPushCutFront000x007
import Cube5.SPushCutFront000x008
import Cube5.SPushCutFront000x009

noncomputable section
namespace Cube5.SPushCut.Front000x
def Needed := (((Front000x000.Needs ∧ Front000x001.Needs) ∧ (Front000x002.Needs ∧ (Front000x003.Needs ∧ Front000x004.Needs))) ∧ ((Front000x005.Needs ∧ Front000x006.Needs) ∧ (Front000x007.Needs ∧ (Front000x008.Needs ∧ Front000x009.Needs))))
theorem reduce (given : Needed) : Removes Front000x000.m0 Front000x009.m10 := (compose (compose (compose (Front000x000.applyAll given.1.1.1) (Front000x001.applyAll given.1.1.2)) (compose (Front000x002.applyAll given.1.2.1) (compose (Front000x003.applyAll given.1.2.2.1) (Front000x004.applyAll given.1.2.2.2)))) (compose (compose (Front000x005.applyAll given.2.1.1) (Front000x006.applyAll given.2.1.2)) (compose (Front000x007.applyAll given.2.2.1) (compose (Front000x008.applyAll given.2.2.2.1) (Front000x009.applyAll given.2.2.2.2)))))
end Cube5.SPushCut.Front000x
#print axioms Cube5.SPushCut.Front000x.reduce

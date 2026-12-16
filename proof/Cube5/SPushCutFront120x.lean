import Cube5.SPushCutFront120x120
import Cube5.SPushCutFront120x123
import Cube5.SPushCutFront120x129
import Cube5.SPushCutFront120x132
import Cube5.SPushCutFront120x137
import Cube5.SPushCutFront120x142
import Cube5.SPushCutFront120x147
import Cube5.SPushCutFront120x152
import Cube5.SPushCutFront120x157
import Cube5.SPushCutFront120x166
import Cube5.SPushCutFront120x173
import Cube5.SPushCutFront120x177

noncomputable section
namespace Cube5.SPushCut.Front120x
def Needed := (((Front120x120.Needs ∧ (Front120x123.Needs ∧ Front120x129.Needs)) ∧ (Front120x132.Needs ∧ (Front120x137.Needs ∧ Front120x142.Needs))) ∧ ((Front120x147.Needs ∧ (Front120x152.Needs ∧ Front120x157.Needs)) ∧ (Front120x166.Needs ∧ (Front120x173.Needs ∧ Front120x177.Needs))))
theorem reduce (given : Needed) : Removes Front120x120.m120 Front120x177.m180 := (compose (compose (compose (Front120x120.applyAll given.1.1.1) (compose (Front120x123.applyAll given.1.1.2.1) (Front120x129.applyAll given.1.1.2.2))) (compose (Front120x132.applyAll given.1.2.1) (compose (Front120x137.applyAll given.1.2.2.1) (Front120x142.applyAll given.1.2.2.2)))) (compose (compose (Front120x147.applyAll given.2.1.1) (compose (Front120x152.applyAll given.2.1.2.1) (Front120x157.applyAll given.2.1.2.2))) (compose (Front120x166.applyAll given.2.2.1) (compose (Front120x173.applyAll given.2.2.2.1) (Front120x177.applyAll given.2.2.2.2)))))
end Cube5.SPushCut.Front120x
#print axioms Cube5.SPushCut.Front120x.reduce

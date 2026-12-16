import Cube5.SPushCutFront010x010
import Cube5.SPushCutFront010x011
import Cube5.SPushCutFront010x012
import Cube5.SPushCutFront010x013
import Cube5.SPushCutFront010x014
import Cube5.SPushCutFront010x015
import Cube5.SPushCutFront010x016
import Cube5.SPushCutFront010x017
import Cube5.SPushCutFront010x018
import Cube5.SPushCutFront010x019

noncomputable section
namespace Cube5.SPushCut.Front010x
def Needed := (((Front010x010.Needs ∧ Front010x011.Needs) ∧ (Front010x012.Needs ∧ (Front010x013.Needs ∧ Front010x014.Needs))) ∧ ((Front010x015.Needs ∧ Front010x016.Needs) ∧ (Front010x017.Needs ∧ (Front010x018.Needs ∧ Front010x019.Needs))))
theorem reduce (given : Needed) : Removes Front010x010.m10 Front010x019.m20 := (compose (compose (compose (Front010x010.applyAll given.1.1.1) (Front010x011.applyAll given.1.1.2)) (compose (Front010x012.applyAll given.1.2.1) (compose (Front010x013.applyAll given.1.2.2.1) (Front010x014.applyAll given.1.2.2.2)))) (compose (compose (Front010x015.applyAll given.2.1.1) (Front010x016.applyAll given.2.1.2)) (compose (Front010x017.applyAll given.2.2.1) (compose (Front010x018.applyAll given.2.2.2.1) (Front010x019.applyAll given.2.2.2.2)))))
end Cube5.SPushCut.Front010x
#print axioms Cube5.SPushCut.Front010x.reduce

import Cube5.SPushCutFront040x040
import Cube5.SPushCutFront040x042
import Cube5.SPushCutFront040x044
import Cube5.SPushCutFront040x045
import Cube5.SPushCutFront040x047
import Cube5.SPushCutFront040x048
import Cube5.SPushCutFront040x049
import Cube5.SPushCutFront040x050
import Cube5.SPushCutFront040x052
import Cube5.SPushCutFront040x054
import Cube5.SPushCutFront040x056
import Cube5.SPushCutFront040x058

noncomputable section
namespace Cube5.SPushCut.Front040x
def Needed := (((Front040x040.Needs ∧ (Front040x042.Needs ∧ Front040x044.Needs)) ∧ (Front040x045.Needs ∧ (Front040x047.Needs ∧ Front040x048.Needs))) ∧ ((Front040x049.Needs ∧ (Front040x050.Needs ∧ Front040x052.Needs)) ∧ (Front040x054.Needs ∧ (Front040x056.Needs ∧ Front040x058.Needs))))
theorem reduce (given : Needed) : Removes Front040x040.m40 Front040x058.m60 := (compose (compose (compose (Front040x040.applyAll given.1.1.1) (compose (Front040x042.applyAll given.1.1.2.1) (Front040x044.applyAll given.1.1.2.2))) (compose (Front040x045.applyAll given.1.2.1) (compose (Front040x047.applyAll given.1.2.2.1) (Front040x048.applyAll given.1.2.2.2)))) (compose (compose (Front040x049.applyAll given.2.1.1) (compose (Front040x050.applyAll given.2.1.2.1) (Front040x052.applyAll given.2.1.2.2))) (compose (Front040x054.applyAll given.2.2.1) (compose (Front040x056.applyAll given.2.2.2.1) (Front040x058.applyAll given.2.2.2.2)))))
end Cube5.SPushCut.Front040x
#print axioms Cube5.SPushCut.Front040x.reduce

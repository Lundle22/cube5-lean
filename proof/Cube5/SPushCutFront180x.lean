import Cube5.SPushCutFront180x180
import Cube5.SPushCutFront180x189
import Cube5.SPushCutFront180x195
import Cube5.SPushCutFront180x201
import Cube5.SPushCutFront180x210
import Cube5.SPushCutFront180x217
import Cube5.SPushCutFront180x225
import Cube5.SPushCutFront180x235

noncomputable section
namespace Cube5.SPushCut.Front180x
def Needed := (((Front180x180.Needs ∧ Front180x189.Needs) ∧ (Front180x195.Needs ∧ Front180x201.Needs)) ∧ ((Front180x210.Needs ∧ Front180x217.Needs) ∧ (Front180x225.Needs ∧ Front180x235.Needs)))
theorem reduce (given : Needed) : Removes Front180x180.m180 Front180x235.m240 := (compose (compose (compose (Front180x180.applyAll given.1.1.1) (Front180x189.applyAll given.1.1.2)) (compose (Front180x195.applyAll given.1.2.1) (Front180x201.applyAll given.1.2.2))) (compose (compose (Front180x210.applyAll given.2.1.1) (Front180x217.applyAll given.2.1.2)) (compose (Front180x225.applyAll given.2.2.1) (Front180x235.applyAll given.2.2.2))))
theorem done : Removes Front180x180.m180 Front180x235.m240 := reduce (by repeat first | constructor | trivial)
end Cube5.SPushCut.Front180x
#print axioms Cube5.SPushCut.Front180x.done

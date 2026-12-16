import Cube5.SPushCutMid360
import Cube5.SPushCutMid375
import Cube5.SPushCutMid391
import Cube5.SPushCutMid412
import Cube5.SPushCutMid441
import Cube5.SPushCutMid473

noncomputable section
namespace Cube5.SPushCut.Mid
def Needed := ((Mid360.Needs ∧ (Mid375.Needs ∧ Mid391.Needs)) ∧ (Mid412.Needs ∧ (Mid441.Needs ∧ Mid473.Needs)))
theorem reduce (given : Needed) : Removes Mid360.m360 Mid473.m480 := (compose (compose (Mid360.applyAll given.1.1) (compose (Mid375.applyAll given.1.2.1) (Mid391.applyAll given.1.2.2))) (compose (Mid412.applyAll given.2.1) (compose (Mid441.applyAll given.2.2.1) (Mid473.applyAll given.2.2.2))))
end Cube5.SPushCut.Mid
#print axioms Cube5.SPushCut.Mid.reduce

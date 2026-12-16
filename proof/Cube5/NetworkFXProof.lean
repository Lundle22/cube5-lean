import Cube5.NetworkFXPack0
import Cube5.NetworkFXPack1
import Cube5.NetworkFXPack2
import Cube5.NetworkFXPack3
import Cube5.NetworkFXPack4
import Cube5.NetworkFXPack5

noncomputable section
namespace Cube5.Network.FX
def allPlans := (List.append (List.append Batch0.plans (List.append Batch1.plans Batch2.plans)) (List.append Batch3.plans (List.append Batch4.plans Batch5.plans)))
theorem allValid : Proven allPlans := (join (join Batch0.valid (join Batch1.valid Batch2.valid)) (join Batch3.valid (join Batch4.valid Batch5.valid)))

end Cube5.Network.FX
#print axioms Cube5.Network.FX.allValid

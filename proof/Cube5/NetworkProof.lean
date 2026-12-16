import Cube5.NetworkPack0
import Cube5.NetworkPack1
import Cube5.NetworkPack2
import Cube5.NetworkPack3
import Cube5.NetworkPack4
import Cube5.NetworkPack5
import Cube5.NetworkPack6
import Cube5.NetworkPack7
import Cube5.NetworkPack8
import Cube5.NetworkPack9

noncomputable section
namespace Cube5.Network
def allPlans := (List.append (List.append (List.append Batch0.plans Batch1.plans) (List.append Batch2.plans (List.append Batch3.plans Batch4.plans))) (List.append (List.append Batch5.plans Batch6.plans) (List.append Batch7.plans (List.append Batch8.plans Batch9.plans))))
theorem allValid : Proven allPlans := (join (join (join Batch0.valid Batch1.valid) (join Batch2.valid (join Batch3.valid Batch4.valid))) (join (join Batch5.valid Batch6.valid) (join Batch7.valid (join Batch8.valid Batch9.valid))))

end Cube5.Network
#print axioms Cube5.Network.allValid

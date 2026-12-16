import Cube5.SPushCutFront020x020
import Cube5.SPushCutFront020x021
import Cube5.SPushCutFront020x022
import Cube5.SPushCutFront020x023
import Cube5.SPushCutFront020x024
import Cube5.SPushCutFront020x025
import Cube5.SPushCutFront020x026
import Cube5.SPushCutFront020x027
import Cube5.SPushCutFront020x028
import Cube5.SPushCutFront020x029
import Cube5.SPushCutFront020x030
import Cube5.SPushCutFront020x031
import Cube5.SPushCutFront020x033
import Cube5.SPushCutFront020x034
import Cube5.SPushCutFront020x035
import Cube5.SPushCutFront020x037
import Cube5.SPushCutFront020x039

noncomputable section
namespace Cube5.SPushCut.Front020x
def Needed := ((((Front020x020.Needs ∧ Front020x021.Needs) ∧ (Front020x022.Needs ∧ Front020x023.Needs)) ∧ ((Front020x024.Needs ∧ Front020x025.Needs) ∧ (Front020x026.Needs ∧ Front020x027.Needs))) ∧ (((Front020x028.Needs ∧ Front020x029.Needs) ∧ (Front020x030.Needs ∧ Front020x031.Needs)) ∧ ((Front020x033.Needs ∧ Front020x034.Needs) ∧ (Front020x035.Needs ∧ (Front020x037.Needs ∧ Front020x039.Needs)))))
theorem reduce (given : Needed) : Removes Front020x020.m20 Front020x039.m40 := (compose (compose (compose (compose (Front020x020.applyAll given.1.1.1.1) (Front020x021.applyAll given.1.1.1.2)) (compose (Front020x022.applyAll given.1.1.2.1) (Front020x023.applyAll given.1.1.2.2))) (compose (compose (Front020x024.applyAll given.1.2.1.1) (Front020x025.applyAll given.1.2.1.2)) (compose (Front020x026.applyAll given.1.2.2.1) (Front020x027.applyAll given.1.2.2.2)))) (compose (compose (compose (Front020x028.applyAll given.2.1.1.1) (Front020x029.applyAll given.2.1.1.2)) (compose (Front020x030.applyAll given.2.1.2.1) (Front020x031.applyAll given.2.1.2.2))) (compose (compose (Front020x033.applyAll given.2.2.1.1) (Front020x034.applyAll given.2.2.1.2)) (compose (Front020x035.applyAll given.2.2.2.1) (compose (Front020x037.applyAll given.2.2.2.2.1) (Front020x039.applyAll given.2.2.2.2.2))))))
end Cube5.SPushCut.Front020x
#print axioms Cube5.SPushCut.Front020x.reduce

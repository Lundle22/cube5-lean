import Cube5.SPushCutFront240x240
import Cube5.SPushCutFront240x251
import Cube5.SPushCutFront240x260
import Cube5.SPushCutFront240x268
import Cube5.SPushCutFront240x279
import Cube5.SPushCutFront240x291
import Cube5.SPushCutFront240x307
import Cube5.SPushCutFront240x322
import Cube5.SPushCutFront240x343

noncomputable section
namespace Cube5.SPushCut.Front240x
def Needed := (((Front240x240.Needs ∧ Front240x251.Needs) ∧ (Front240x260.Needs ∧ Front240x268.Needs)) ∧ ((Front240x279.Needs ∧ Front240x291.Needs) ∧ (Front240x307.Needs ∧ (Front240x322.Needs ∧ Front240x343.Needs))))
theorem reduce (given : Needed) : Removes Front240x240.m240 Front240x343.m360 := (compose (compose (compose (Front240x240.applyAll given.1.1.1) (Front240x251.applyAll given.1.1.2)) (compose (Front240x260.applyAll given.1.2.1) (Front240x268.applyAll given.1.2.2))) (compose (compose (Front240x279.applyAll given.2.1.1) (Front240x291.applyAll given.2.1.2)) (compose (Front240x307.applyAll given.2.2.1) (compose (Front240x322.applyAll given.2.2.2.1) (Front240x343.applyAll given.2.2.2.2)))))
end Cube5.SPushCut.Front240x
#print axioms Cube5.SPushCut.Front240x.reduce

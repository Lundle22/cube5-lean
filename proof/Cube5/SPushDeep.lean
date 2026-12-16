import Cube5.NetStampSingleFast
import Cube5.SPushCutResults

noncomputable section
namespace Cube5.SPushDeep
open NetStamp Delay

theorem leaf {xs ys : List Cell} (p z : Cell)
        (safe : Safe (On (p :: xs)) (On (z :: ys)))
        (fresh : z ∉ p :: xs ∧ z ∉ ys) :
        Single.Report xs ys (2^p.val) := by
    intro i h
    change (2^p.val : Nat).testBit i.val = true at h
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
    have eq : p = i := Fin.ext h
    subst i
    exact .inr ⟨z,fresh,by rw [put_on]; exact safe⟩

end Cube5.SPushDeep
#print axioms Cube5.SPushDeep.leaf

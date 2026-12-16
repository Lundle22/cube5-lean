import Cube5.NetStampSingle
import Cube5.NetStampFast

namespace Cube5.NetStamp.Single
open Packed Delay Network

theorem fastCertify (xs ys : List Cell) (z : Cell) (cs : List Stamp)
    (roots : List Cell) (s e r a v m : Nat)
    (ok : faster xs ys z cs a a v 1 m roots s e r = true ∧
      (s ||| lineMask roots) &&& m = m) : Report xs ys m := by
  refine certify xs ys z cs roots s e r a v m ⟨?_,ok.2⟩
  have yes := ok.1
  simp only [faster,fastTest_eq,Bool.and_eq_true] at yes
  rw [validate,Bool.and_eq_true]
  exact ⟨by simpa only [Bool.and_eq_true] using yes.1,walkP_ok (by decide) yes.2⟩

end Cube5.NetStamp.Single
#print axioms Cube5.NetStamp.Single.fastCertify

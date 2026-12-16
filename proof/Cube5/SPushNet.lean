import Cube5.SPushNext
import Cube5.SPushNetTotalSet
import Cube5.SPushNetFlipSet

noncomputable section

namespace Cube5.SPushNet
open Orbit Outside Delay

def recipes : List Network.Plan := TotalSet.recipes ++ FlipSet.recipes

theorem checked : Proven recipes := SPushNet.append TotalSet.checked FlipSet.checked

def Requested (ys : List Cell) : Prop :=
  SPushNext.Requested ys ∧ ¬ Covered recipes (On ys)

def Pending : Prop :=
  ∀ ys, Requested ys → Minimum Requested full ys → Answer (On ys) full

theorem previous (given : Pending) : SPushNext.Pending := by
  intro ys h least
  by_cases held : Covered recipes (On ys)
  · exact answer checked held
  apply given ys ⟨h,held⟩
  intro xs hx
  exact least xs hx.1

theorem single (given : Pending) : Defenses.SingleRest :=
  SPushNext.single (previous given)

end Cube5.SPushNet

#print axioms Cube5.SPushNet.checked
#print axioms Cube5.SPushNet.single

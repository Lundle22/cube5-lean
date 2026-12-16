import Cube5.SPushNet
import Cube5.SPushFixPlusSet

noncomputable section

namespace Cube5.SPushFix
open Orbit Outside Delay

def recipes : List Network.Plan := PlusSet.recipes

theorem checked : SPushNet.Proven recipes := PlusSet.checked

def Requested (ys : List Cell) : Prop :=
  SPushNet.Requested ys ∧ ¬ SPushNet.Covered recipes (On ys)

def Pending : Prop :=
  ∀ ys, Requested ys → Minimum Requested full ys → Answer (On ys) full

theorem previous (given : Pending) : SPushNet.Pending := by
  intro ys h least
  by_cases held : SPushNet.Covered recipes (On ys)
  · exact SPushNet.answer checked held
  apply given ys ⟨h,held⟩
  intro xs hx
  exact least xs hx.1

theorem single (given : Pending) : Defenses.SingleRest :=
  SPushNet.single (previous given)

end Cube5.SPushFix

#print axioms Cube5.SPushFix.checked
#print axioms Cube5.SPushFix.single

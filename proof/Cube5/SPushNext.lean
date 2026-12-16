import Cube5.SPush
import Cube5.SPushNextMainSet
import Cube5.SPushNextRemapSet
import Cube5.SPushNextLSet
import Cube5.SPushNextShiftSet

namespace Cube5.SPushNext
open Orbit Outside Delay

def recipes : List SPush.Recipe := (MainSet.recipes ++ RemapSet.recipes) ++ (LSet.recipes ++ ShiftSet.recipes)

theorem checked : SPush.Valid recipes := 
  SPush.append (SPush.append MainSet.checked RemapSet.checked)
    (SPush.append LSet.checked ShiftSet.checked)

/-- Keep only the old requests that also evade this collection of layouts. -/
def Requested (ys : List Cell) : Prop :=
  SPush.Requested ys ∧ ¬ SPush.Covered recipes (On ys)

def Pending : Prop :=
  ∀ ys, Requested ys → Minimum Requested full ys → Answer (On ys) full

theorem previous (given : Pending) : SPush.Pending := by
  intro ys h least
  by_cases held : SPush.Covered recipes (On ys)
  · exact SPush.answer checked held
  apply given ys ⟨h,held⟩
  intro xs hx
  exact least xs hx.1

theorem single (given : Pending) : Defenses.SingleRest :=
  SPush.single (previous given)

end Cube5.SPushNext

#print axioms Cube5.SPushNext.checked
#print axioms Cube5.SPushNext.single

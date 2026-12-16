import Cube5.QuietSeal
namespace Cube5.QuietPlans
open NetStamp Packed NetStamp.Rows

theorem pullCase (xs : List Cell) (v : View) {ys : List Cell}
    (h : Holds ys) (eq : lineMask ys = lineMask (xs.map v.f)) : Holds xs := by
  apply v.relocate h
  intro i
  rw [← lineMask_spec,← lineMask_spec,eq]

end Cube5.QuietPlans
#print axioms Cube5.QuietPlans.pullCase

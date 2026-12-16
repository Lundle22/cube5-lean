import Cube5.PickAxisBook
import Cube5.CenterTriangleThin

namespace Cube5.Progress

/- Center and off-center openings are independent. Each argument to draw
   is still required. No computational search result is assumed. -/
theorem remainingEmpty : PickAxis.needs = [] := rfl

theorem noncenter (one : Defenses.SingleRest) : OutsideDefense := by
  apply PickAxis.noncenter one
  rw [remainingEmpty]
  simp [Mixed.Supply]

theorem draw (main : Orbit.Reduced CenterTriangle.thin CenterTriangle.goal)
    (normal : CenterTriangle.NormalPlan) (exceptional : CenterTriangle.OtherPlan)
    (one : Defenses.SingleRest) :
    ∀ p, DrawAt p :=
  draw_of_branches (CenterTriangle.reducedCenter main normal exceptional)
    (noncenter one)

end Cube5.Progress

import Cube5.Book
import Cube5.Enter
import Cube5.Five
import Cube5.Completeness

namespace Cube5

/-- The four groups of remaining claims in the proposed strategy.
    This structure has no supplied inhabitant in the present development. -/
structure Remaining : Prop where
  main : Five
  bothTaken : Twin
  alternate : Four 41
  outside : EnterCases

theorem center_of_cases (main : Five) (bothTaken : Twin) (alternate : Four 41) :
    CenterDefense :=
  center_from_three (three_of_four (four_of_five main bothTaken) alternate)

/-- Conditional reduction. This theorem still takes a proof of Remaining. -/
theorem draw_of_remaining (cases : Remaining) : ∀ p, DrawAt p :=
  draw_of_branches (center_of_cases cases.main cases.bothTaken cases.alternate)
    (outside_of_enter cases.outside)

/-- An alternative route is a single accepted certificate for the empty game. -/
theorem draw_of_certificate {cert : Certificate}
    (checked : cert.check [] [] = true) : ∀ p, DrawAt p :=
  Certificate.empty_criterion.mp ⟨cert, checked⟩

end Cube5

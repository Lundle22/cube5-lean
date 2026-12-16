import Cube5.FamilyOpen
import Cube5.Orbit

namespace Cube5.FamilyOpen

open Orbit Enter Outside

theorem Flexible.relabel {a b : Marks} {f g : Cell → Cell} (plan : Flexible a b)
    (iso : LineAutomorphism f g) : Flexible (a ∘ f) (b ∘ f) := by
  obtain ⟨i,free,attack,defense,safe⟩ := plan
  have quiet {x y : Marks} (calm : Quiet x y) : Quiet (x ∘ f) (y ∘ f) := by
    intro j legal win
    rw [iso.put, iso.win] at win
    exact calm _ legal win
  refine ⟨g i, ?_, ?_, ?_, ?_⟩
  · change Free a b (f (g i))
    rwa [iso.right]
  · rw [iso.put, iso.right]
    exact quiet attack
  · rw [iso.put, iso.right]
    exact quiet defense
  · rw [iso.put, iso.right]
    exact safe.relabel iso

def ReducedChoices (family : List Cell → Prop) (b : Marks) : Prop :=
  ∀ xs, family xs → Minimum family b xs → Flexible (On xs) b

theorem ReducedChoices.expand {family : List Cell → Prop} {b : Marks}
    (given : ReducedChoices family b) (xs : List Cell) (ok : family xs) :
    Flexible (On xs) b := by
  induction xs using WellFounded.induction (measure rank).wf with
  | h xs smaller =>
    by_cases minimal : Minimum family b xs
    · exact given xs ok minimal
    apply Classical.byContradiction
    intro bad
    apply minimal
    intro ys member f g sym same relabel
    apply Nat.le_of_not_gt
    intro strict
    have ans : Flexible (On ys) b := smaller ys strict member
    have result := ans.relabel sym
    rw [same, relabel] at result
    exact bad result

def mixed (xs : List Cell) : Prop :=
  ∃ ys : List Cell, ys.length = 2 ∧ Clear ys ∧ xs = 124 :: 93 :: ys

theorem outside_of_representatives (one : Reduced (side [93] full) full)
    (both : ReducedChoices mixed other) : OutsideDefense :=
  flexible (outside one)
    (fun ys len c => both.expand _ ⟨ys,len,c,rfl⟩)

end Cube5.FamilyOpen


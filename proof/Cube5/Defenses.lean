import Cube5.SwitchMain
import Cube5.AllRows
import Cube5.FamilySide
import Cube5.FamilySideBulk

namespace Cube5.Defenses
open Orbit Outside

abbrev Alternate :=
  Reduced (Exchange.Sample [62,83] AxisNext.alt 2 Colors.alt) AxisNext.alt

abbrev SingleSample := Exchange.Sample [93] full 3 Colors.one

/-- An O defense must handle every next X move. Positions in the local
    forest proofs already have replies, as do the three complete starts. -/
def SingleRest : Prop :=
  ∀ xs, SingleSample xs → Minimum SingleSample full xs → ¬ FamilySide.checked xs →
    ∀ p, Free (On xs) full p → ¬ FamilySide.Bulk.Covered (On (p :: xs)) →
      Delay.Answer (On (p :: xs)) full

theorem single (pending : SingleRest) : Reduced SingleSample full := by
  intro xs s least
  by_cases done : FamilySide.checked xs
  · exact FamilySide.solved done
  have size : xs.length = 4 := s.1.size
  apply Safe.of_step (a := On xs) (b := full) (on_short (by omega))
  right
  intro p hp
  have clear := s.1.quiet p hp
  rw [put_on] at clear ⊢
  refine ⟨clear,?_⟩
  by_cases checked : FamilySide.Bulk.Covered (On (p :: xs))
  · have has : On (p :: xs) 93 := List.mem_cons_of_mem p (s.1.required (by decide))
    exact (FamilySide.Bulk.hold has checked).2.1
  exact pending xs s least done p hp checked

structure Outer : Prop where
  one : SingleRest
  mix : FamilyOpen.ReducedChoices FamilyOpen.mixed other

theorem center (main : Turn.Main) (both : Both) (alt : Alternate) : CenterDefense := by
  have altCases : AxisNext.QuietFour :=
    fun xs s has size quiet => expand (FamilyCut.alternateAll Colors.alt_ok alt)
      xs ⟨s,has,size,quiet⟩
  exact center_from_three (three_of_four
    (Turn.four (Turn.choose main) (bothOfRepresentatives both)) (AxisNext.four altCases))

theorem outside (rest : Outer) : OutsideDefense :=
  FamilyOpen.outside_of_representatives
    (FamilyCut.outerAll Colors.one_ok (single rest.one)) rest.mix

/-- These four premises are still open. The delayed-block table requires
    no premise, and only the unproved outside replies are requested. -/
theorem draw (main : Turn.Main) (both : Both) (alt : Alternate)
    (outer : Outer) : ∀ p, DrawAt p :=
  draw_of_branches (center main both alt) (outside outer)

end Cube5.Defenses

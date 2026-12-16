import Cube5.Defenses
import Cube5.MixedCompleted
import Cube5.MixedOrbitRows
import Cube5.MixedSwap

namespace Cube5.Mixed
open MixedOrbit
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem completePart : ∀ e ∈ selected, Defended e := by
  exact cert

/-- A position can be resolved by a new fourth move, or by providing
    just the missing replies for the fourth move 33. -/
def Missing (p q : Cell) : Prop :=
  ∀ r, r ∉ MixedOpen.denied → r ≠ p → r ≠ q →
    ¬ Known directMasks exceptionMasks p q r →
    otherWay directMasks exceptionMasks p q r ≠ true → response p q r

def Remaining : Prop := ∀ e ∈ pending, Defended e ∨ Missing e.1 e.2

theorem mixed (rest : Remaining) :
    FamilyOpen.ReducedChoices FamilyOpen.mixed Outside.other :=
  MixedOrbit.reduce completePart (by
    intro e entry
    have ok := eligible e (List.mem_append.mpr (.inr entry))
    rcases rest e entry with done | missing
    · exact done
    apply supplement general extra ok
    intro r fresh rp rq uncovered
    by_cases closed : otherWay directMasks exceptionMasks e.1 e.2 r = true
    · exact alt general extra closed
    exact missing r fresh rp rq uncovered closed)

theorem outside (single : Defenses.SingleRest) (rest : Remaining) : OutsideDefense :=
  Defenses.outside ⟨single,mixed rest⟩

/-- Each missing mixed representative still needs a fourth O move with
    a full defense. All rows in selected have already been discharged. -/
structure Outer : Prop where
  one : Defenses.SingleRest
  mix : Remaining

theorem draw (main : Turn.Main) (both : Defenses.Both) (alt : Defenses.Alternate)
    (outer : Outer) : ∀ p, DrawAt p :=
  draw_of_branches (Defenses.center main both alt) (outside outer.one outer.mix)

end Cube5.Mixed


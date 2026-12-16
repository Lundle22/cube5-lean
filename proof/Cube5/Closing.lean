import Cube5.Resolved
import Cube5.TwinForced
import Cube5.Late11

namespace Cube5.Late

open Delay

/-- If the ordinary center schedule could produce either late mask on
    the next move, the current O decision already has a full defense. -/
theorem late_predecessors {a actual : Marks} {p u v : Cell}
    (center : a 62) (pre : First a Reverse.five Reverse.order6 u)
    (pos : Position a Reverse.five [u] actual)
    (legal : Free a (Put (Board Reverse.five [u]) v) p)
    (lateStep : Reverse.Routed (Put a p)) :
    ¬ Win a ∧ actual = On Reverse.actualSix ∧ Answer a actual :=
  Reverse.all_predecessors exceptions center pre pos legal lateStep

theorem delayed87 :
    Twin.Defend (On [62,64,72,12,37,112]) (On [87,83,100,91,0]) :=
  Twin.force95 intervention11

/-- This is the remaining conditional claim. None of the certified
    decisions have to be supplied again. -/
theorem draw_if_covered (main : PendingMain parents)
    (quiet : TwinQuiet) (delayed : Twin.Remainder)
    (alternate : Four 41) (outside : Outside.Cases) : ∀ p, DrawAt p :=
  remaining_draw ⟨main, quiet, Twin.reduce_delayed intervention11 delayed, alternate, outside⟩

end Cube5.Late

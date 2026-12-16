import Cube5.SPushCutMid
import Cube5.SPushCutTail
import Cube5.SPushCutResults

namespace Cube5.SPushCut

theorem later : Removes Mid360.m360 0 := by
    have mid : Mid.Needed := by
        refine ⟨⟨trivial, ?_, trivial⟩, trivial, ?_, trivial⟩
        · exact exchange (x := 6) (y := 9) (r := 5) (u := 7) r390 s0 (by decide +kernel) (by decide +kernel)
        · exact exchange (x := 7) (y := 82) (r := 32) (u := 57) r464 s0 (by decide +kernel) (by decide +kernel)
    exact compose (Mid.reduce mid) Tail.done

end Cube5.SPushCut
#print axioms Cube5.SPushCut.later

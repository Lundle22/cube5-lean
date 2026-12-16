import Cube5.SPushCutClose000
import Cube5.SPushCutClose010
import Cube5.SPushCutClose020
import Cube5.SPushCutClose040
import Cube5.SPushCutClose060
import Cube5.SPushCutClose090
import Cube5.SPushCutClose120
import Cube5.SPushCutClose180
import Cube5.SPushCutClose240
import Cube5.SPushCutLater

namespace Cube5.SPushCut
set_option maxHeartbeats 25000000
set_option maxRecDepth 45000
theorem eliminated : Removes initial 0 := by
    rw [show initial = Front000x000.m0 by decide +kernel]
    exact (compose (compose (compose Close000.chain Close010.chain) (compose Close020.chain (compose Close040.chain Close060.chain))) (compose (compose Close090.chain Close120.chain) (compose Close180.chain (compose Close240.chain later))))

theorem allExtras (xs : List Cell) (size : xs.length = 4)
        (nd : xs.Nodup) (within : xs ⊆ freeCells)
        (quiet : ¬ Win (marks xs)) : Delay.Answer (marks xs) Outside.full := by
    apply Classical.byContradiction
    intro wrong
    have h : Hard xs := ⟨size,nd,within,quiet,wrong⟩
    cases xs with
    | nil => simp at size
    | cons i rs =>
        cases rs with
        | nil => simp at size
        | cons j rest =>
            have ne : i ≠ j := by
                rintro rfl
                exact (List.nodup_cons.mp nd).1 List.mem_cons_self
            have edge := eliminated start _ h i List.mem_cons_self j (List.mem_cons_of_mem _ List.mem_cons_self) ne
            simp at edge

theorem complete : Defenses.SingleRest := single eliminated
end Cube5.SPushCut
#print axioms Cube5.SPushCut.complete

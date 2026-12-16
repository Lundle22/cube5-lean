import Cube5.TileStamp

namespace Cube5.FamilySide
open Packed

/-- One certified collection of disjoint local defenses handles any X5
    in a whole set of cells, with the same O5 response. -/
theorem replyGroup {xs ys : List Cell} (moves : List Cell) (q : Cell) (tiles : List TileStamp)
    (ok : q ∉ moves ++ xs ∧ q ∉ ys ∧
      combineTiles (lineMask (moves ++ xs)) (lineMask (q :: ys)) (blocked (q :: ys)) tiles 0 0 = true) :
    Branches xs ys (lineMask moves) := by
  intro p bit
  have hp := (lineMask_spec p moves).mp bit
  have sub (i : Cell) (h : On (p :: xs) i) : On (moves ++ xs) i := by
    apply List.mem_append.mpr
    rcases List.mem_cons.mp h with rfl | old
    · exact .inl hp
    exact .inr old
  exact ⟨q, fun hit => ok.1 (sub _ hit), ok.2.1,
    (finishTiles Solid.empty ok.2.2).less_attack sub⟩

end Cube5.FamilySide

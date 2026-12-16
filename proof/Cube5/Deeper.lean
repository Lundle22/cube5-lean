import Cube5.TileStamp

namespace Cube5.Packed

variable {xs ys pool : List Cell}

/-- The ninth-turn response remains the same on every cell of a safe pool. -/
theorem sweep (z : Cell) (tiles : List TileStamp)
    (ok : z ∉ pool ++ xs ∧ z ∉ ys ∧
      combineTiles (lineMask (pool ++ xs)) (lineMask (z :: ys)) (blocked (z :: ys)) tiles 0 0 = true) :
    Branches xs ys (lineMask pool) := by
  intro p bit
  have hp := (lineMask_spec p pool).mp bit
  have sub (i : Cell) (h : On (p :: xs) i) : On (pool ++ xs) i := by
    apply List.mem_append.mpr
    rcases List.mem_cons.mp h with rfl | old
    · exact .inl hp
    exact .inr old
  exact ⟨z, fun hit => ok.1 (sub _ hit), ok.2.1, (finishTiles Solid.empty ok.2.2).less_attack sub⟩

theorem deeper (z : Cell) (legal : z ∉ pool ++ xs ∧ z ∉ ys)
    (next : Safe (On (pool ++ xs)) (On (z :: ys))) :
    PairBook xs ys (raster (lineMask pool) pool) := by
  intro p r bit
  obtain ⟨hp, hr⟩ := (raster_spec pool pool p r).mp bit
  have sub (i : Cell) (h : On (r :: p :: xs) i) : On (pool ++ xs) i := by
    apply List.mem_append.mpr
    rcases List.mem_cons.mp h with rfl | next
    · exact .inl hr
    rcases List.mem_cons.mp next with rfl | old
    · exact .inl hp
    exact .inr old
  exact ⟨z, fun hit => legal.1 (sub _ hit), legal.2, next.less_attack sub⟩

end Cube5.Packed

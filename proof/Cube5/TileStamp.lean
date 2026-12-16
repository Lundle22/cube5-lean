import Cube5.PairBook

namespace Cube5.Packed

structure TileStamp where
  support : Nat
  covered : Nat
  proof : Solid support covered

def stamp (w s e : Nat)
    (check : unique (slots catalog w) = true ∧
      lineMask (slots catalog w) = s ∧ matched (placed catalog w) = e) : TileStamp :=
  ⟨s, e, by
    rw [← check.2.1, ← check.2.2]
    exact applyPattern catalog w check.1⟩

def combineTiles (a b edges : Nat) : List TileStamp → Nat → Nat → Bool
  | [], s, e => a &&& (s ||| b) == 0 && (edges ||| e) == 2^109 - 1
  | z :: zs, s, e => (s &&& z.support == 0) &&
      combineTiles a b edges zs (s ||| z.support) (e ||| z.covered)

variable {xs ys pool : List Cell}

theorem finishTiles {zs : List TileStamp} {s e : Nat}
    (prior : Solid s e)
    (pass : combineTiles (lineMask xs) (lineMask ys) (blocked ys) zs s e = true) :
    Safe (On xs) (On ys) := by
  induction zs generalizing s e with
  | nil =>
    simp only [combineTiles, Bool.and_eq_true, beq_iff_eq] at pass
    exact prior.safe pass.1 pass.2
  | cons z zs ih =>
    simp only [combineTiles, Bool.and_eq_true, beq_iff_eq] at pass
    exact ih (prior.join z.proof pass.1) pass.2

theorem cacheHit (z : Cell) (tiles : List TileStamp)
    (ok : z ∉ pool ++ xs ∧ z ∉ ys ∧
      combineTiles (lineMask (pool ++ xs)) (lineMask (z :: ys)) (blocked (z :: ys)) tiles 0 0 = true) :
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
  exact ⟨z, fun hit => ok.1 (sub _ hit), ok.2.1,
    (finishTiles Solid.empty ok.2.2).less_attack sub⟩

end Cube5.Packed

import Cube5.GridBits
import Cube5.Certificate
import Cube5.Templates

namespace Cube5.Packed

/-- Each bit represents one ordered pair of X moves, with a fixed O move
    between the two. The last O move can depend on the pair. -/
def PairBook (xs ys : List Cell) (mask : Nat) : Prop :=
  ∀ p r : Cell, mask.testBit (128 * p.val + r.val) = true →
    ∃ z, z ∉ r :: p :: xs ∧ z ∉ ys ∧ Safe (On (r :: p :: xs)) (On (z :: ys))

variable {xs ys pool : List Cell} {a b : Nat}

def catalog : Library := ⟨Pattern.get, Pattern.size, Pattern.proofs, Pattern.bounds⟩

/-- One stronger X board covers both orders of every pair in the pool. -/
theorem poolHit (z : Cell) (ws : List Nat)
    (ok : z ∉ pool ++ xs ∧ z ∉ ys ∧ accepts catalog (pool ++ xs) (z :: ys) ws = true) :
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
  exact ⟨z, fun hit => ok.1 (sub _ hit), ok.2.1, (accepts_sound ok.2.2).less_attack sub⟩

theorem pairJoin (left : PairBook xs ys a) (right : PairBook xs ys b) :
    PairBook xs ys (a ||| b) := by
  intro p r bit
  rw [Nat.testBit_or, Bool.or_eq_true] at bit
  exact bit.elim (left p r) (right p r)

theorem takePair {m : Nat} (q : Cell) (first room : List Cell)
    (book : PairBook xs (q :: ys) m)
    (ok : q ∉ first ++ xs ∧ q ∉ ys ∧ room ≠ [] ∧
      lineMask room ||| lineMask xs ||| lineMask (q :: ys) = 2^125 - 1 ∧
      raster (lineMask room) first &&& m = raster (lineMask room) first) :
    Branches xs ys (lineMask first) := by
  intro p hp
  have inFirst := (lineMask_spec p first).mp hp
  obtain ⟨legal, unmarked, roomExists, full, covered⟩ := ok
  have notP : q ≠ p := by rintro rfl; exact legal (List.mem_append.mpr (.inl inFirst))
  refine ⟨q, fun h => (List.mem_cons.mp h).elim notP
    (fun h' => legal (List.mem_append.mpr (.inr h'))), unmarked, ?_⟩
  have hit (r : Cell) (hr : r ∈ room) : m.testBit (128 * p.val + r.val) = true := by
    have inRect := (raster_spec first room p r).mpr ⟨inFirst, hr⟩
    rw [← covered, Nat.testBit_and, Bool.and_eq_true] at inRect
    exact inRect.2
  have clear : ¬ Win (On (p :: xs)) := by
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil room roomExists
    obtain ⟨_, _, _, next⟩ := book p r (hit r hr)
    exact fun w => next.noWin (win_mono (fun _ old => List.mem_cons_of_mem r old) w)
  apply Safe.of_step clear
  right
  intro r fr
  have node : (lineMask room ||| lineMask xs ||| lineMask (q :: ys)).testBit r.val = true := by
    rw [full, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true r.isLt
  simp only [Nat.testBit_or, Bool.or_eq_true, lineMask_spec] at node
  have hr : r ∈ room := (node.resolve_right fr.2).resolve_right
    (fun old => fr.1 (List.mem_cons_of_mem p old))
  obtain ⟨z, fz, fresh, safe⟩ := book p r (hit r hr)
  rw [put_on]
  exact ⟨safe.noWin, .inr ⟨z, ⟨fz, fresh⟩, by rw [put_on]; exact safe⟩⟩

end Cube5.Packed

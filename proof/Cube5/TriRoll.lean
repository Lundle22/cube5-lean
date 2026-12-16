import Cube5.TriBook

namespace Cube5.TriGrid
open Packed
variable {xs ys : List Cell} {m n : Nat}

/-- Test a power-of-two interval starting at each bit in parallel. -/
def run : Nat → Nat → Nat
  | 0, a => a
  | k+1, a =>
    let t := run k a
    t &&& (t >>> (2^k))

theorem run_bit (n a i j : Nat) (bound : j < 2^n)
    (bit : (run n a).testBit i = true) : a.testBit (i + j) = true := by
  induction n generalizing i j with
  | zero =>
    have zero : j = 0 := by simp at bound; exact bound
    simpa [zero,run] using bit
  | succ k ih =>
    rw [run,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at bit
    by_cases left : j < 2^k
    · exact ih i j left bit.1
    rw [Nat.pow_succ] at bound
    have right := ih _ (j-2^k) (by omega) bit.2
    first | rwa [show i + 2^k + (j-2^k) = i+j by omega] at right
          | rwa [show 2^k + i + (j-2^k) = i+j by omega] at right

/-- Each row has 125 real cells and three padding bits. A run of length
    64 followed by another starting 61 cells later tests just the real bits. -/
def finished (denied : List Cell) (a : Nat) : Nat :=
  let t := run 6 (a ||| C denied ||| collisions singles)
  t &&& (t >>> 61)

theorem finished_bit {p q r : Cell} {denied : List Cell}
    (complete : (finished denied m).testBit (index p q 0) = true)
    (ne : q ≠ p) (fresh : r ∉ denied) (rp : r ≠ p) (rq : r ≠ q) :
    m.testBit (index p q r) = true := by
  simp only [finished,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at complete
  suffices test : (m ||| C denied ||| collisions singles).testBit (index p q r) = true by
    simpa only [Nat.testBit_or,distinct ne rp rq,Bool.or_false,Bool.or_eq_true,
      cspec, fresh,or_false] using test
  by_cases first : r.val < 64
  · have hit := run_bit 6 _ _ r.val first complete.1
    simpa only [index,Fin.val_zero,Nat.add_zero] using hit
  · have hit := run_bit 6 _ _ (r.val - 61) (by change r.val - 61 < 64; omega) complete.2
    first
    | rwa [show index p q 0 + 61 + (r.val-61) = index p q r by unfold index; simp; omega] at hit
    | rwa [show 61 + index p q 0 + (r.val-61) = index p q r by unfold index; simp; omega] at hit

def encoded : List (Cell × List Cell) → Nat
  | [] => 0
  | (p, qs) :: rows => raster (lineMask qs) [p] ||| encoded rows

def expanded : List (Cell × List Cell) → Nat
  | [] => 0
  | (p, qs) :: rows => (A [p] &&& B qs) ||| expanded rows

theorem expand_bit (rows : List (Cell × List Cell)) (p q : Cell) :
    (encoded rows).testBit (128*p.val + q.val) = true →
    (expanded rows).testBit (index p q 0) = true := by
  induction rows with
  | nil => simp [encoded,expanded]
  | cons a rows ih =>
    obtain ⟨x,ys⟩ := a
    simp only [encoded,expanded,Nat.testBit_and,Nat.testBit_or,Bool.or_eq_true,
      Bool.and_eq_true,raster_spec,aspec,bspec]
    exact Or.imp_right ih

def heads : List (Cell × List Cell) → List Cell
  | [] => []
  | (p,qs)::rest => p :: (qs ++ heads rest)

theorem encode_cells {rows : List (Cell × List Cell)} {p q : Cell}
    (bit : (encoded rows).testBit (128*p.val + q.val) = true) :
    p ∈ heads rows ∧ q ∈ heads rows := by
  induction rows with
  | nil => simp [encoded] at bit
  | cons a rows ih =>
    obtain ⟨x,ys⟩ := a
    rw [encoded,Nat.testBit_or,Bool.or_eq_true,raster_spec,List.mem_singleton] at bit
    simp only [heads,List.mem_append,List.mem_cons]
    rcases bit with ⟨rfl,hq⟩ | h
    · exact ⟨.inl rfl,.inr (.inl hq)⟩
    · exact ⟨.inr (.inr (ih h).1),.inr (.inr (ih h).2)⟩

private theorem all_step {as bs : List Cell} (room : as.length + bs.length < 125)
    (next : ∀ p, Free (On as) (On bs) p →
      ∃ q, q ∉ p :: as ∧ q ∉ bs ∧ Safe (On (p :: as)) (On (q :: bs))) :
    Safe (On as) (On bs) := by
  have some : ∃ p, Free (On as) (On bs) p := by
    apply Classical.byContradiction
    intro no
    have total := cover_length (l := List.finRange 125) (xs := as ++ bs)
      (by decide +kernel) (by
        intro p _
        by_cases marked : p ∈ as
        · exact List.mem_append.mpr (.inl marked)
        exact List.mem_append.mpr (.inr (Classical.byContradiction
          (fun bad => no ⟨p,marked,bad⟩))))
    simp at total
    omega
  obtain ⟨p,h⟩ := some
  obtain ⟨_,_,_,future⟩ := next p h
  apply Safe.of_step (a := On as) (b := On bs) (fun w => future.noWin (win_mono (fun i hi => List.mem_cons_of_mem p hi) w))
  right
  intro x hx
  obtain ⟨q,fx,fy,after⟩ := next x hx
  rw [put_on]
  exact ⟨after.noWin,.inr ⟨q,⟨fx,fy⟩,by rw [put_on];exact after⟩⟩

theorem all_rows (v : Cell) (rows : List (Cell × List Cell)) (book : Book xs (v :: ys) m)
    (legal : v ∉ heads rows ++ xs ++ ys)
    (room : xs.length + ys.length + 3 < 125)
    (covered : let a := expanded rows &&& C [0]
               a &&& finished (v :: xs ++ ys) m = a) :
    Middle xs ys (encoded rows) := by
  intro p q ne bit
  obtain ⟨hp,hq⟩ := encode_cells bit
  simp only [List.mem_append,not_or] at legal
  refine ⟨v,?_,legal.2,?_⟩
  · simp only [List.mem_cons,not_or]
    exact ⟨fun e => legal.1.1 (e ▸ hq),fun e => legal.1.1 (e ▸ hp),legal.1.2⟩
  have first : (expanded rows &&& C [0]).testBit (index p q 0) = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,cspec]
    exact ⟨expand_bit _ _ _ bit, List.mem_cons_self⟩
  dsimp only at covered
  rw [← covered,Nat.testBit_and,Bool.and_eq_true] at first
  apply all_step (by simp; omega)
  intro r fr
  apply book
  apply finished_bit first.2 ne
  · simp only [Free,On,List.mem_cons,List.mem_append,not_or] at fr ⊢
    exact ⟨⟨fr.2.1,fr.1.2.2⟩,fr.2.2⟩
  · exact fun e => fr.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl e))))
  · exact fun e => fr.1 (List.mem_cons.mpr (.inl e))

def slice (x : Cell) (a : Nat) :=
  let rows := (a <<< (16384*x.val)) &&& A [x]
  rows ^^^ (rows &&& collisions singles)

/-- Fix one early mark, then fold a table of answers one turn back. -/
theorem promote (x : Cell) (mid : Middle (x::xs) ys m) : Book xs ys (slice x m) := by
  intro p q r bit
  let rows := (m <<< (16384*x.val)) &&& A [x]
  have ok : rows.testBit (index p q r) = true ∧ (collisions singles).testBit (index p q r) ≠ true := by
    change (rows ^^^ (rows &&& collisions singles)).testBit (index p q r) = true at bit
    have good (a b i : Nat) (u : (a ^^^ (a &&& b)).testBit i = true) :
        a.testBit i = true ∧ b.testBit i ≠ true := by
      rw [Nat.testBit_xor,Nat.testBit_and] at u
      revert u
      generalize a.testBit i = aa
      generalize b.testBit i = bb
      cases aa <;> cases bb <;> decide
    exact good rows _ _ bit
  have diff := (avoid ok.2 [q] (List.mem_map.mpr ⟨q,(by decide +kernel : ∀ z : Cell, z ∈ List.finRange 125) q,rfl⟩)).2 List.mem_cons_self
  have mark := ok.1
  simp only [rows,Nat.testBit_and,Nat.testBit_shiftLeft,Bool.and_eq_true,aspec,List.mem_singleton] at mark
  have actual := mark.1.2
  have eq := mark.2
  subst p
  rw [show index x q r - 16384*x.val = 128*q.val+r.val by unfold index; omega] at actual
  exact mid q r (fun e => diff (List.mem_singleton.mpr e)) actual

end Cube5.TriGrid

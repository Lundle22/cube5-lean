import Cube5.QuadCatalog

namespace Cube5.QuadMask
open Packed

def next (p q r : Cell) (m : Nat) :=
  if m.testBit (atPair p q) && m.testBit (atPair r p) && m.testBit (atPair r q)
  then (m >>> (128*p.val)) &&& (m >>> (128*q.val)) &&& (m >>> (128*r.val)) &&& (2^125-1)
  else 0

theorem branch {xs ys : List Cell} {m : Nat}
    (c : Cert xs ys m) (p q r : Cell) :
    Branches (r :: q :: p :: xs) ys (next p q r m) := by
  intro u h
  unfold Bit next at h
  split at h
  · rename_i b
    simp only [Bool.and_eq_true] at b
    simp only [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight] at h
    refine c p q r u b.1.1 b.1.2 ?_ b.2 ?_ ?_
    · simpa only [atPair,Nat.add_comm] using h.1.1.1
    · simpa only [atPair,Nat.add_comm] using h.1.1.2
    · simpa only [atPair,Nat.add_comm] using h.1.2
  simp at h

def rows (p q r : Cell) : List Nat → Nat
  | [] => 0
  | m :: tail => next p q r m ||| rows p q r tail

theorem run {xs ys : List Cell} {ms : List Nat}
    (book : Catalog xs ys ms) (p q r : Cell) :
    Branches (r :: q :: p :: xs) ys (rows p q r ms) := by
  induction ms with
  | nil =>
    intro u h
    simp [rows,Bit] at h
  | cons m ms ih =>
    exact merge (branch (book m List.mem_cons_self) p q r)
      (ih (fun t ht => book t (List.mem_cons_of_mem m ht)))

theorem solve {xs ys : List Cell} {ms : List Nat} (book : Catalog xs ys ms)
    (p q r : Cell)
    (check : rows p q r ms ||| lineMask (r :: q :: p :: xs) ||| lineMask ys = 2^125-1)
    (room : ∃ w : Cell, w ∉ r :: q :: p :: xs ∧ w ∉ ys) :
    Safe (On (r :: q :: p :: xs)) (On ys) := by
  obtain ⟨w,a,b⟩ := room
  refine finish (run book p q r) check ⟨w,in_board _,?_⟩
  have ok : (rows p q r ms ||| lineMask (r :: q :: p :: xs) ||| lineMask ys).testBit w.val = true := by
    rw [check,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true w.isLt
  simp only [Nat.testBit_or,Bool.or_eq_true,lineMask_spec] at ok
  exact (ok.resolve_right b).resolve_right a

end Cube5.QuadMask

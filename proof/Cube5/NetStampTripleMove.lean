import Cube5.NetStampTriple
import Cube5.Book

namespace Cube5.NetStamp.Triple
open Network Packed QuadMask Delay Rows Book
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

structure Strip where
  plane : Plane
  lift : Nat
  drop : Nat

def push (f : Plane → Nat) (k n : Nat) : List Strip → Nat
  | [] => 0
  | z :: zs => (((n &&& f z.plane) <<< (k*z.lift)) >>> (k*z.drop)) ||| push f k n zs

def send (ss : List Strip) (n : Nat) : Nat :=
  push Plane.down 1 (push Plane.across 128 n ss) ss

def Works (f : Cell → Cell) (ss : List Strip) : Prop :=
  (∀ z ∈ ss, checked (2^125-1) z.plane = true) ∧
    ∀ i : Cell, ∃ z ∈ ss, bitRow z.plane i = true ∧ i.val + z.lift = (f i).val + z.drop
instance (f : Cell → Cell) (ss : List Strip) : Decidable (Works f ss) := by
  unfold Works; infer_instance

variable {f : Cell → Cell} {ss : List Strip} {n m k : Nat} {x y z : Cell} {xs ys : List Cell}

private theorem shift {h : Plane → Nat} {s : Strip} {i j : Nat} (mem : s ∈ ss)
    (orig : n.testBit i = true) (row : (h s.plane).testBit i = true)
    (eq : i + k*s.lift = j + k*s.drop) : (push h k n ss).testBit j = true := by
  induction ss with
  | nil => cases mem
  | cons t ts ih =>
    rw [push,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp mem with rfl|mem
    · left
      rw [Nat.testBit_shiftRight,Nat.add_comm (k*s.drop),← eq,Nat.testBit_shiftLeft,Nat.add_sub_cancel,
        Nat.testBit_and,orig,row,decide_eq_true (show k * s.lift ≤ i + k * s.lift by omega)]
      rfl
    exact .inr (ih mem)

theorem sent (ok : Works f ss) (hit : n.testBit (atPair y z) = true) :
    (send ss n).testBit (atPair (f y) (f z)) = true := by
  obtain ⟨a,ha,va,ea⟩ := ok.2 y
  obtain ⟨b,hb,vb,eb⟩ := ok.2 z
  have row := valid (ok.1 a ha) y z
  have col := valid (ok.1 b hb) (f y) z
  have h := shift (h := Plane.across) (k := 128) (j := atPair (f y) z)
    ha hit (row.2.1.trans va) (by unfold atPair; omega)
  exact shift (h := Plane.down) (k := 1) hb h (col.2.2.trans vb) (by unfold atPair; omega)

theorem mapAnswer {g : Cell → Cell} (u : LineAutomorphism f g) {a b : Marks}
    (h : Answer (a ∘ f) (b ∘ f)) : Answer a b := by
  rcases h with full | ⟨q,fq,next⟩
  · exact .inl (fun p fp => full (g p) (by simpa only [Free,Function.comp_apply,u.right] using fp))
  refine .inr ⟨f q,fq,?_⟩
  rw [u.put] at next
  have rev := next.relabel u.symm
  have cancel (a : Marks) : (a ∘ f) ∘ g = a := by
    funext i
    simp only [Function.comp_apply,u.right]
  rwa [cancel,cancel] at rev

theorem transport (moves : List CubeMove) (strips : List Strip) {x' : Cell}
    (ok : Works (act moves) strips)
    (fixed : (∀ i : Cell, act moves i ∈ xs ↔ i ∈ xs) ∧ (∀ i : Cell, act moves i ∈ ys ↔ i ∈ ys))
    (hx : act moves x = x')
    (report : Double.Report (x' :: xs) ys m) (n : Nat) (sub : send strips n &&& m = send strips n) :
    Double.Report (x :: xs) ys n := by
  intro r u h
  have hit := sent ok h
  rw [← sub,Nat.testBit_and,Bool.and_eq_true] at hit
  have ans := report _ _ hit.2
  obtain ⟨g,iso⟩ := reversible moves
  apply mapAnswer iso.symm
  have swap (i j : Cell) : g i = j ↔ i = act moves j := by
    constructor
    · intro e; rw [← e,iso.right]
    · intro e; rw [e,iso.left]
  have base (l : List Cell) (eq : ∀ i, act moves i ∈ l ↔ i ∈ l) (i : Cell) :
      g i ∈ l ↔ i ∈ l := by rw [← eq (g i),iso.right]
  have eq : On (u :: r :: x :: xs) ∘ g = On (act moves u :: act moves r :: x' :: xs) := by
    funext i; apply propext
    simp only [On,Function.comp_apply,List.mem_cons,swap,hx,base xs fixed.1]
  have rest : On ys ∘ g = On ys := funext (fun i => propext (base ys fixed.2 i))
  rwa [eq,rest]

theorem save (n : Nat) (r : Double.Report xs ys m) (h : m = n) :
    Double.Report xs ys n := h ▸ r

theorem empty : Double.Report xs ys 0 := by
  intro i j t; simp at t
private theorem off {r u : Cell} (ne : r ≠ u) (n : Nat) :
    (diagonal n).testBit (atPair r u) = false := by
  induction n with
  | zero => simp [diagonal]
  | succ n ih =>
    have diff : 128*n+n ≠ atPair r u := by
      unfold atPair
      intro eq
      apply ne
      apply Fin.ext
      omega
    simp [diagonal,Nat.testBit_or,Nat.testBit_two_pow,diff,ih]


def Done (xs ys : List Cell) (x : Cell) : Prop :=
  ∀ y, Free (On (x :: xs)) (On ys) y → Safe (On (y :: x :: xs)) (On ys)

theorem done (r : Double.Report (x :: xs) ys n) (enough : Double.enough (x :: xs) ys n)
    (size : xs.length + ys.length < 122) : Done xs ys x := by
  intro y fy
  apply Double.step _ (by simp; omega)
  intro u fu
  have hy : y ∈ Double.space (x :: xs) ys := List.mem_filter.mpr ⟨in_board _,decide_eq_true fy⟩
  have hu : u ∈ Double.space (x :: xs) ys := List.mem_filter.mpr ⟨in_board _,decide_eq_true
    ⟨fun e => fu.1 (List.mem_cons_of_mem _ e),fu.2⟩⟩
  have ne : y ≠ u := fun e => fu.1 (List.mem_cons.mpr (.inl e.symm))
  have bit := (raster_spec _ _ _ _).mpr ⟨hy,hu⟩
  unfold Double.enough at enough
  rw [← enough,Nat.testBit_and,Nat.testBit_or,off ne,Bool.or_false,Bool.and_eq_true] at bit
  exact r _ _ bit.1

end Cube5.NetStamp.Triple
#print axioms Cube5.NetStamp.Triple.transport
#print axioms Cube5.NetStamp.Triple.done

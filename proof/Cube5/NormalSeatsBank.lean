import Cube5.NormalSeatsCore

namespace Cube5.NormalSeats
open CenterPushN Packed NetStamp

abbrev Ticket := (Cell × Cell) × Nat
abbrev Bank := List Ticket

def Sound (ts : Bank) : Prop := ∀ t ∈ ts, Secured t.1.1 t.1.2 t.2

theorem add {x y : Cell} {m : Nat} {ts : Bank} (one : Secured x y m) (old : Sound ts) :
    Sound (((x,y),m) :: ts) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | h
  · exact one
  exact old _ h

theorem join {ts us : Bank} (a : Sound ts) (b : Sound us) : Sound (ts ++ us) := by
  intro v hv
  exact (List.mem_append.mp hv).elim (a _) (b _)

theorem empty : Sound [] := fun _ h => False.elim (by simp at h)

def found (bank : Bank) (x y : Cell) : Nat :=
  ((bank.find? (fun t => t.1 == (x,y))).map Prod.snd).getD 0

theorem read {bank : Bank} (ok : Sound bank) (x y : Cell) :
    Secured x y (found bank x y) := by
  unfold found
  cases e : bank.find? (fun t => t.1 == (x,y)) with
  | none =>
    intro p hit
    change Nat.testBit 0 p.val = true at hit
    simp at hit
  | some t =>
    have good := ok t (List.mem_of_find?_eq_some e)
    have ht := List.find?_some e
    have eq : t.1 = (x,y) := eq_of_beq ht
    rw [eq] at good
    exact good

def Left (f : Cell → Cell → Nat) : Prop :=
  ∀ x y : Cell, chosen x y = true → ∀ p, Free (On [x,y,91,62]) base p →
    (f x y).testBit p.val = false → Full x y p

def Seats : Prop := ∀ x y : Cell, chosen x y = true → Done [x,y,62]

theorem close {f : Cell → Cell → Nat} (ok : ∀ x y, Secured x y (f x y))
    (rest : Left f) : Seats := by
  intro x y use
  have eq : On [91,x,y,62] = On [x,y,91,62] := by
    funext i
    simp [On,or_left_comm,or_comm,or_assoc]
  unfold Done
  rw [eq]
  apply Network.Pairs.step (by simp [pieces])
  intro p h
  cases e : (f x y).testBit p.val
  · exact rest _ _ use _ h e
  exact ok x y p e

theorem extend {f g : Cell → Cell → Nat} (a : ∀ x y, Secured x y (f x y))
    (b : ∀ x y, Secured x y (g x y)) : ∀ x y, Secured x y (f x y ||| g x y) :=
  fun x y => Single.combine (a x y) (b x y)

end Cube5.NormalSeats
#print axioms Cube5.NormalSeats.close


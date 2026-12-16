import Cube5.QuietColors

namespace Cube5.QuietPlans
open Packed QuadMask Network NetStamp NetStamp.Rows NetStamp.Triple Delay Book CenterTriangle
set_option maxHeartbeats 1800000

variable {a b c i j : Cell} {xs ys : List Cell} {m n : Nat}

theorem View.injective (v : View) {i j : Cell} (h : v.f i = v.f j) : i = j := by
  obtain ⟨g,iso⟩ := v.auto
  simpa only [iso.left] using congrArg g h

theorem View.transfer (v : View) (h : Holds (xs.map v.f)) : Holds xs := by
  obtain ⟨g,iso⟩ := v.auto
  have e : goal ∘ g = goal := by
    funext i; apply propext
    change g i ∈ guards ↔ i ∈ guards
    rw [← v.fixed (g i),iso.right]
  intro q
  apply mapAnswer iso.symm
  unfold Holds at h
  have eq : On (xs.map v.f ++ [62]) = On (xs ++ [62]) ∘ g := by
    rw [on_map iso,List.map_append,List.map_cons,List.map_nil,v.center]
  rw [eq,← e] at h
  apply h
  intro p hp
  rw [iso.symm.put,iso.symm.win]
  exact q (g p) hp

theorem View.relocate (v : View) (h : Holds ys)
    (eq : ∀ i, i ∈ ys ↔ i ∈ xs.map v.f) : Holds xs :=
  v.transfer (switch eq h)

def Keeps (v : View) :=
  ∀ i : Cell, color (v.f i) = color i ∧ level (v.f i) = level i

instance (v : View) : Decidable (Keeps v) := by unfold Keeps; infer_instance

theorem View.extra (v : View) (h : Extra i) : Extra (v.f i) := by
  intro k
  apply h
  rw [List.mem_cons,v.fixed] at k
  exact List.mem_cons.mpr (k.imp_left (fun e => v.injective (e.trans v.center.symm)))

theorem View.eligible (v : View) (k : Keeps v) (h : Eligible xs i) :
    Eligible (xs.map v.f) (v.f i) := by
  refine ⟨v.extra h.1,?_,?_⟩
  · intro m
    obtain ⟨j,mj,eq⟩ := List.mem_map.mp m
    exact h.2.1 (v.injective eq ▸ mj)
  intro j mem
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mem
  rw [(k i).1,(k x).1,(k i).2,(k x).2]
  exact h.2.2 _ mx

theorem View.covers (v : View) (k : Keeps v) (h : Covers (xs.map v.f)) : Covers xs := by
  intro r u hr hu n
  exact v.transfer (h _ _ (v.eligible k hr) (v.eligible k hu) (fun e => n (v.injective e)))

def Region (a : Cell) (n : Nat) :=
  ∀ b c : Cell, n.testBit (atPair b c) = true → Covers [a,b,c]

theorem united (h : Region a m) (k : Region a n) : Region a (m ||| n) := by
  intro b c hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  exact hit.elim (h b c) (k b c)

theorem moved (v : View) (k : Keeps v) (fix : v.f a = a)
    (h : Region a n) : Region a (pull v.strips n) := by
  intro b c hit
  apply v.covers k
  simp only [List.map_cons,List.map_nil,fix]
  exact h _ _ (pulled v.ok hit)

def singleton (b c : Cell) := Nat.lor (Nat.shiftLeft 1 (atPair b c)) (Nat.shiftLeft 1 (atPair c b))

theorem unit (h : Covers [a,b,c]) : Region a (singleton b c) := by
  intro x y hit
  change ((1 <<< atPair b c) ||| (1 <<< atPair c b)).testBit (atPair x y) = true at hit
  simp only [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
    Bool.or_eq_true,decide_eq_true_eq,atPair] at hit
  rcases hit with e|e
  · have hx : x = b := Fin.ext (by omega)
    have hy : y = c := Fin.ext (by omega)
    rwa [hx,hy]
  · have hx : x = c := Fin.ext (by omega)
    have hy : y = b := Fin.ext (by omega)
    rw [hx,hy]
    exact exchange (fun i => by simp only [List.mem_cons,or_assoc,or_left_comm,or_comm]) h

theorem saveRegion (target : Nat) (h : Region a n) (e : n = target) : Region a target := e ▸ h

def Near (a i : Cell) : Prop :=
  Extra i ∧ i ≠ a ∧ color i = color a ∧ a.val ≤ first i

instance (a i : Cell) : Decidable (Near a i) := by unfold Near; infer_instance

def Anchor (a : Cell) : Prop := ∀ i j, Near a i → Near a j → i ≠ j → Covers [a,i,j]

theorem anchor (p : Plane) (h : Region a n)
    (good : fastChecked (2^125-1) p = true ∧ (∀ i, Near a i → bitRow p i = true) ∧
      (p.across &&& p.down) &&& (n ||| diagonal 125) = (p.across &&& p.down)) :
    Anchor a := by
  intro i j hi hj ne
  obtain ⟨test,mem,full⟩ := good
  rw [fastChecked_eq] at test
  obtain ⟨_,r,u⟩ := valid test i j
  have inside : (p.across &&& p.down).testBit (atPair i j) = true := by
    rw [Nat.testBit_and,r,u,mem i hi,mem j hj]; rfl
  rw [← full,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true] at inside
  apply h
  exact inside.2.resolve_right (by
    suffices ∀ k : Nat, (diagonal k).testBit (atPair i j) = false by simp [this]
    intro k
    induction k with
    | zero => simp [diagonal]
    | succ k ih =>
      have diff : 128*k+k ≠ atPair i j := by
        unfold atPair; intro eq; apply ne; apply Fin.ext; omega
      simp [diagonal,Nat.testBit_or,Nat.testBit_two_pow,diff,ih])

end Cube5.QuietPlans
#print axioms Cube5.QuietPlans.anchor

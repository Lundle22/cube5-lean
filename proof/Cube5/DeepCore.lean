import Cube5.NetStampSingleFast

namespace Cube5.Deep
open Delay Packed QuadMask Network.Pairs
abbrev pre : List Cell := [112,41,24,91,33,0]
abbrev core : List Cell := [31,62,104]

def Known (m : Nat) := ∀ xs : List Cell, lineMask xs = m → Answer (On xs) (On pre)
def edge (r u : Cell) : Nat := 2 ^ atPair r u ||| 2 ^ atPair u r

theorem confirm {xs : List Cell} {z : Cell} (m : Nat)
    (plan : Safe (On xs) (On (z :: pre))) (check : z ∉ xs ∧ z ∉ pre ∧ lineMask xs = m) :
    Known m := by
  intro ys eq
  have same : On ys = On xs := by
    funext i
    apply propext
    change i ∈ ys ↔ i ∈ xs
    rw [← lineMask_spec,← lineMask_spec,eq,check.2.2]
  rw [same]
  exact .inr ⟨z,⟨check.1,check.2.1⟩,by rwa [put_on]⟩

private theorem eqAt {r u i j : Cell} (e : atPair r u = atPair i j) :
    r = i ∧ u = j := by
  unfold atPair at e
  constructor <;> apply Fin.ext <;> omega

theorem assign {m : Nat} (h : Known m) (x y r u : Cell)
    (test : lineMask (u :: r :: y :: x :: core) = m) : Answered x y (edge r u) := by
  intro i j hit
  simp only [edge,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hit
  rcases hit with a|a
  · obtain ⟨rfl,rfl⟩ := eqAt a
    exact h _ test
  obtain ⟨rfl,rfl⟩ := eqAt a
  apply h
  simp only [lineMask] at test ⊢
  rw [← test,← Nat.or_assoc,Nat.or_comm (2^r.val) (2^u.val),Nat.or_assoc]

end Cube5.Deep
#print axioms Cube5.Deep.confirm
#print axioms Cube5.Deep.assign

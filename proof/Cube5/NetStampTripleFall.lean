import Cube5.NetStampTripleMove
import Cube5.DeepCore

namespace Cube5.NetStamp.Triple
open Delay Packed QuadMask
variable {xs ys ds : List Cell} {p q : Cell}

theorem one (p q : Cell) (plan : Safe (On (p :: xs)) (On (q :: ys)))
    (check : q ∉ p :: xs ∧ q ∉ ys) : Single.Report xs ys (2^p.val) := by
  intro u test
  have same : p = u := by
    apply Fin.ext
    simpa only [Bit,Nat.testBit_two_pow,decide_eq_true_eq] using test
  subst u
  exact .inr ⟨q,check,by rwa [put_on]⟩

private theorem eqAt {r u i j : Cell} (e : atPair r u = atPair i j) :
    r = i ∧ u = j := by
  unfold atPair at e
  constructor <;> apply Fin.ext <;> omega

theorem fall (r u : Cell) (q : Cell)
    (plan : Safe (On ds) (On (q :: ys)))
    (check : q ∉ ds ∧ q ∉ ys ∧ lineMask (u :: r :: xs) = lineMask ds) :
    Double.Report xs ys (Deep.edge r u) := by
  intro i j hit
  have eq : lineMask (j :: i :: xs) = lineMask ds := by
    simp only [Deep.edge,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with a|a
    · obtain ⟨rfl,rfl⟩ := eqAt a
      exact check.2.2
    obtain ⟨rfl,rfl⟩ := eqAt a
    rw [← check.2.2]
    simp only [lineMask]
    ac_rfl
  have same : On (j :: i :: xs) = On ds := by
    funext b; apply propext
    change b ∈ j :: i :: xs ↔ b ∈ ds
    rw [← lineMask_spec,← lineMask_spec,eq]
  rw [same]
  exact .inr ⟨q,⟨check.1,check.2.1⟩,by rwa [put_on]⟩

def Family (xs ys : List Cell) : Prop :=
  ∀ x, Free (On xs) (On ys) x → Done xs ys x

theorem finish (ps : List Cell) (all : ∀ x ∈ ps, Done xs ys x)
    (ok : Double.space xs ys ⊆ ps) : Family xs ys := by
  intro x fx
  exact all x (ok (List.mem_filter.mpr ⟨in_board _,decide_eq_true fx⟩))

end Cube5.NetStamp.Triple
#print axioms Cube5.NetStamp.Triple.one
#print axioms Cube5.NetStamp.Triple.fall


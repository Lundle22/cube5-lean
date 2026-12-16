import Cube5.TriRoll
import Cube5.MixedOpen
import Cube5.MixedOpenBook

namespace Cube5.Mixed
open TriGrid MixedOpen

abbrev Table (m : Nat) := Book [124,93] [33,31,0,62] m

def oneBit (p q r : Cell) : Nat := 2^(index p q r)

theorem atPoint {p q r : Cell}
    (checked : ∃ z, z ∉ [r,q,p,124,93] ∧ z ∉ [33,31,0,62] ∧
      Safe (On [r,q,p,124,93]) (On (z :: [33,31,0,62]))) :
    Table (oneBit p q r) := by
  intro i j k bit
  rw [oneBit,Nat.testBit_two_pow,decide_eq_true_eq] at bit
  unfold index at bit
  have hp : i = p := Fin.ext (by omega)
  have hq : j = q := Fin.ext (by omega)
  have hr : k = r := Fin.ext (by omega)
  rwa [hp,hq,hr]

def answered (m : Nat) (p q : Cell) : Prop :=
  (finished denied m).testBit (index p q 0) = true

instance (m : Nat) (p q : Cell) : Decidable (answered m p q) := by
  unfold answered
  infer_instance

theorem full {m : Nat} (t : Table m) : Grid (answered m) := by
  apply of_book _ t
  intro p q ok first r clear rp rq
  exact finished_bit first ok.2.2.1 clear rp rq

theorem closed {m : Nat} {p q : Cell} (t : Table m) (ok : Eligible p q)
    (done : answered m p q) :
    FamilyOpen.Flexible (On [124,93,p,q]) Outside.other :=
  canonical (full t) ok done

theorem startSafe {m : Nat} {p q : Cell} (t : Table m) (ok : Eligible p q)
    (done : answered m p q) :
    Safe (On [124,93,p,q]) (On [33,31,0,62]) := by
  have answers := full t p q ok done
  have old : ¬ Win (On [124,93,p,q]) := on_short (by simp)
  apply Safe.of_step old
  right
  intro i hi
  have free : i ∉ denied ∧ i ≠ p ∧ i ≠ q := by
    simp only [denied,Free,On,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi ⊢
    exact ⟨⟨hi.1.1,hi.1.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2,hi.2.1⟩,hi.1.2.2⟩
  have bit := finished_bit (m := m) (denied := denied) (p := p) (q := q) (r := i)
      done ok.2.2.1 free.1 free.2.1 free.2.2
  obtain ⟨z,clear,_,safe⟩ := t p q i bit
  have eq : Put (On [124,93,p,q]) i = On [124,93,p,q,i] := by
    funext j
    simp [Put,On,or_assoc,or_left_comm,or_comm]
  rw [eq]
  refine ⟨?_,answers i free.1 free.2.1 free.2.2⟩
  have same : On [124,93,p,q,i] = On [i,q,p,124,93] := by
    funext j
    simp [On,or_assoc,or_left_comm,or_comm]
  rw [same]
  exact safe.noWin

def accepted (m : Nat) (p q : Cell) :=
  decide (p ∉ denied ∧ q ∉ denied ∧ q ≠ p ∧ (p ∈ danger → q ∉ danger)) &&
    (finished denied m).testBit (index p q 0)

theorem checkedPairs {m : Nat} {pairs : List (Cell × Cell)}
    (t : Table m) (test : pairs.all (fun row => accepted m row.1 row.2) = true) :
    ∀ p q, (p,q) ∈ pairs → FamilyOpen.Flexible (On [124,93,p,q]) Outside.other := by
  intro p q member
  have ok := (List.all_eq_true.mp test) (p,q) member
  change accepted m p q = true at ok
  rw [accepted,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact closed t ok.1 ok.2

end Cube5.Mixed

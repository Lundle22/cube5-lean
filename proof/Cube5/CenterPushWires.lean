import Cube5.CenterPushNetwork
import Cube5.NetworkWiring

namespace Cube5.Triangle
open Network Delay
variable {xs os roots slots : List Cell} {g : Wiring} {t : Table} {z : Cell}

def Mobile (t : Table) (g : Wiring) (slots roots xs os : List Cell) : Prop :=
  (slots ++ roots).Nodup ∧
  (∀ i ∈ slots ++ roots, i ∉ xs ∧ i ∉ os ∧ t.mate i = i ∧ (t.left i ≠ i → i ∈ slots)) ∧
  (∀ i ∈ slots, t.left i = t.right i) ∧
  (∀ l ∈ lines, ∀ i ∈ l, t.left i ∈ l → i ∈ slots → g.first i ∈ l ∧ g.second i ∈ l)

set_option synthInstance.maxSize 1000 in
instance (t : Table) (g : Wiring) (slots roots xs os : List Cell) :
    Decidable (Mobile t g slots roots xs os) := by
  unfold Mobile
  infer_instance

def verify (t : Table) (xs os : List Cell) (z : Cell) (g : Wiring)
    (slots roots : List Cell) : Bool :=
  checked t xs (z :: os) && decide (z ∉ os) && slots.all (rule g (slots ++ roots)) &&
    decide (Mobile t g slots roots xs (z :: os))

def Responds (xs os : List Cell) (g : Wiring) (slots roots : List Cell) : Prop :=
  ∀ ds, ds ⊆ slots ++ roots → Independent g ds → Answer (On (ds ++ xs)) (On os)

def Solves (xs os : List Cell) (g : Wiring) (slots roots : List Cell) : Prop :=
  ∀ ds, ds ⊆ slots ++ roots → Independent g ds → Safe (On (ds ++ xs)) (On os)

theorem solve (ok : verify t xs os z g slots roots = true) :
    Solves xs (z :: os) g slots roots := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨test,_⟩,valid⟩,nd,members,privateSlot,move⟩ := ok
  have inc : slots ⊆ slots ++ roots := fun _ h => List.mem_append_left _ h
  have ns := (List.pairwise_append.mp nd).1
  obtain ⟨linked,ends⟩ := rule_sound valid inc
  have room : Flexible t (On xs) (On (z :: os)) slots (slots ++ roots) (Edge g) := by
    refine ⟨?_,fun i hi => ⟨inc hi,privateSlot i hi⟩,?_,ends⟩
    · intro i hi
      obtain ⟨a,b,c,d⟩ := members i hi
      exact ⟨⟨a,b⟩,c,d⟩
    · intro l hl i hi si li j edge
      have both := move l hl i hi li si
      rcases edge with rfl | rfl | rfl
      · exact hi
      · exact both.1
      · exact both.2
  intro ds sub free
  have moves := assigned (fixed := []) valid inc ns nd (fun _ _ h => List.not_mem_nil h) free
  rw [List.append_nil] at moves
  have saved := flexible_safe test room (On ds) (fun _ h => sub h) moves
  have eq : (fun i => On xs i ∨ On ds i) = On (ds ++ xs) := by
    funext i
    exact propext (by simp only [On,List.mem_append,or_comm])
  rw [eq] at saved
  exact saved

theorem respond (ok : verify t xs os z g slots roots = true) : Responds xs os g slots roots := by
  have family := solve ok
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨test,fresh⟩,_⟩,_,members,_,_⟩ := ok
  intro ds sub free
  have saved := family ds sub free
  have legal : z ∉ ds ++ xs := by
    intro m
    rcases List.mem_append.mp m with left | right
    · exact (members z (sub left)).2.1 List.mem_cons_self
    unfold checked at test
    exact (of_decide_eq_true test).1 z right List.mem_cons_self
  exact .inr ⟨z,⟨legal,fresh⟩,by rw [put_on]; exact saved⟩

end Cube5.Triangle

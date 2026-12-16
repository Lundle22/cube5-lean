import Cube5.NetworkMatch
import Cube5.FamilyLateLeaf

namespace Cube5.Network
open Packed FamilyLate

structure Wiring where
  first : Cell → Cell
  second : Cell → Cell
  level : Cell → Nat
  bits : Cell → Nat

def value (stride word : Nat) (p : Cell) :=
  (word >>> (stride * p.val)) &&& (2^stride - 1)

noncomputable def wires (a b order stride book : Nat) : Wiring :=
  ⟨parent a,parent b,value 7 order,value stride book⟩

variable {g : Wiring} {slots domain : List Cell}

def Edge (g : Wiring) (p q : Cell) : Prop :=
  q = p ∨ q = g.first p ∨ q = g.second p

def rule (g : Wiring) (domain : List Cell) (p : Cell) : Bool :=
  let a := g.first p
  let b := g.second p
  if p == a then b == p && g.bits p == 0
  else
    (lineMask domain).testBit a.val && (lineMask domain).testBit b.val &&
    decide (g.level a < g.level p) && decide (g.level b < g.level p) &&
    (g.bits p == if a = b then g.bits a else g.bits a ^^^ g.bits b)

def Code (g : Wiring) (f : Word) := ∃ k, ∀ i, f i = (g.bits i).testBit k

theorem rule_sound (test : slots.all (rule g domain) = true) (inc : slots ⊆ domain) :
    Linked (Code g) slots (Edge g) g.level ∧
      (∀ i ∈ slots, ∀ j, Edge g i j → j ∈ domain) := by
  have data (i : Cell) (hi : i ∈ slots) := List.all_eq_true.mp test i hi
  constructor
  · intro i m
    refine ⟨.inl rfl,?_⟩
    rintro f h ⟨k,fk⟩ ⟨j,hj⟩ same
    have ok := data i m
    simp only [rule,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [fk,hj]
    split at ok <;> simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,lineMask_spec] at ok
    · rw [ok.2]
      simp
    · obtain ⟨⟨⟨⟨_,_⟩,a⟩,b⟩,eq⟩ := ok
      have agree1 := same _ (.inr (.inl rfl)) a
      have agree2 := same _ (.inr (.inr rfl)) b
      rw [fk,hj] at agree1 agree2
      rw [eq]
      split
      · exact agree1
      · rw [Nat.testBit_xor,Nat.testBit_xor,agree1,agree2]
  · intro i m j edge
    have ok := data i m
    simp only [rule,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq,lineMask_spec] at ok
    split at ok <;> simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,lineMask_spec] at ok
    · rename_i yes
      rcases edge with rfl | h | h
      · exact inc m
      · exact (h.trans yes.symm).symm ▸ inc m
      · exact (h.trans ok.1).symm ▸ inc m
    · rcases edge with rfl | h | h
      · exact inc m
      · exact h.symm ▸ ok.1.1.1.1
      · exact h.symm ▸ ok.1.1.1.2

def Independent (g : Wiring) (ds : List Cell) : Prop :=
  ∀ wanted : Word, ∃ k, ∀ i ∈ ds, (g.bits i).testBit k = wanted i

def Fits (g : Wiring) (slots domain : List Cell) (denied : Marks) : Prop :=
  ∃ f : Cell → Cell,
    (∀ i ∈ slots, f i ∈ domain ∧ Edge g i (f i) ∧ ¬ denied (f i)) ∧
    ∀ i ∈ slots, ∀ j ∈ slots, f i = f j → i = j

theorem assigned (test : slots.all (rule g domain) = true) (inc : slots ⊆ domain)
    (ns : slots.Nodup) (nd : domain.Nodup) {ds fixed : List Cell}
    (apart : ∀ i ∈ domain, i ∉ fixed)
    (free : Independent g ds) : Fits g slots domain (On (ds ++ fixed)) := by
  obtain ⟨s,ends⟩ := rule_sound test inc
  refine match_free s ns nd inc ends _ ?_
  intro wanted
  obtain ⟨k,ok⟩ := free wanted
  refine ⟨fun i => (g.bits i).testBit k,⟨k,fun _ => rfl⟩,?_⟩
  intro i h
  obtain ⟨mem,test⟩ := List.mem_filter.mp h
  classical
  have used := of_decide_eq_true test
  exact ok i ((List.mem_append.mp used).resolve_right (apart i mem))

end Cube5.Network

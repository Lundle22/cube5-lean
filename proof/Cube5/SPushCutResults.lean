import Cube5.SPushCutGraph
import Cube5.SPushReplyRow390
import Cube5.SPushReplyRow464

noncomputable section
namespace Cube5.SPushCut
open Outside Delay QuadMask Packed

def Result (xs : List Cell) : Prop := ¬ Win (marks xs) → Answer (marks xs) full

theorem result_of_safe {xs : List Cell} {z : Cell}
        (defense : Safe (On (xs ++ [93])) (On [z,31,124,0,62]))
        (fresh : z ∉ xs ++ [93] ∧ z ∉ ([31,124,0,62] : List Cell)) : Result xs := by
    intro _
    rw [show full = On [31,124,0,62] from put_on [124,0,62] 31]
    exact .inr ⟨z,fresh,by rw [put_on];exact defense⟩

theorem rename {xs : List Cell} (answer : Result xs) (t : Move) {ys : List Cell}
        (same : lineMask (xs ++ [93]) = lineMask (ys.map t.f ++ [93])) : Result ys := by
    have eq : marks xs = marks (ys.map t.f) := by
        funext i
        apply propext
        unfold marks On
        rw [← lineMask_spec,← lineMask_spec,same]
    intro no
    unfold Result at answer
    rw [eq] at answer
    rw [← t.map ys] at no ⊢
    apply t.answer
    exact answer (fun w => no ((t.iso.win _).mpr w))

theorem seed {x y r u : Cell} {xs : List Cell} (a : Result xs) (t : Move)
        (same : lineMask (xs ++ [93]) = lineMask ([u,r,y,x].map t.f ++ [93])) :
        OpenPair x y (singleton r u ||| singleton u r) := by
    have answer : Result [u,r,y,x] := rename a t same
    intro p q h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨rfl,rfl⟩ : p = r ∧ q = u := by simpa using (raster_spec [r] [u] p q).mp h
      exact answer
    · obtain ⟨e1,e2⟩ : p = u ∧ q = r := by simpa using (raster_spec [u] [r] p q).mp h
      subst p q
      have swap : marks [r,u,y,x] = marks [u,r,y,x] := by
          funext i
          simp [marks,On,or_comm,or_left_comm,or_assoc]
      rw [swap]
      exact answer

theorem exchange {x y r u : Cell} {m : Nat} {xs : List Cell} (a : Result xs)
        (t : Move) (same : lineMask (xs ++ [93]) = lineMask ([u,r,y,x].map t.f ++ [93]))
        (mask : singleton r u ||| singleton u r = m) : OpenPair x y m := by
    rw [← mask]
    exact seed a t same

theorem restrict {x y : Cell} {m n : Nat} (a : OpenPair x y m)
        (included : n &&& m = n) : OpenPair x y n := by
    intro r u h
    have eq := congrArg (fun z => z.testBit (atPair r u)) included
    exact a r u (by simpa [Nat.testBit_and,h] using eq)

theorem r390 : Result [6,9,5,7] := by
    intro no
    rw [show full = On [31,124,0,62] from put_on [124,0,62] 31]
    exact SPushReply.Row390.done no

theorem r464 : Result [7,82,32,57] := by
    intro no
    rw [show full = On [31,124,0,62] from put_on [124,0,62] 31]
    exact SPushReply.Row464.done no

theorem r123 : Result [3,33,63,123] := by
    intro no
    exact False.elim (no ⟨[3,33,63,93,123],by decide +kernel,by unfold marks On;decide +kernel⟩)

theorem r118 : Result [18,43,68,118] := by
    intro no
    exact False.elim (no ⟨[18,43,68,93,118],by decide +kernel,by unfold marks On;decide +kernel⟩)

theorem r100 : Result [61,63,75,100] := by
    intro _
    apply Or.inr
    apply FamilySide.Bulk.answer
    refine ⟨id,id,LineAutomorphism.identity,rfl,.inr (.inr ?_)⟩
    change FamilySide.ForestMore.Fits (On [61,63,75,100,93])
    constructor
    · exact fun _ h => (by decide +kernel : ([61,63,75,100,93] : List Cell) ⊆ FamilySide.ForestMore.allowed) h
    all_goals unfold FamilySide.Sparse On; decide +kernel

theorem r101 : Result [60,61,63,101] := by
    intro _
    apply Or.inr
    apply FamilySide.Bulk.answer
    refine ⟨id,id,LineAutomorphism.identity,rfl,.inr (.inr ?_)⟩
    change FamilySide.ForestMore.Fits (On [60,61,63,101,93])
    constructor
    · exact fun _ h => (by decide +kernel : ([60,61,63,101,93] : List Cell) ⊆ FamilySide.ForestMore.allowed) h
    all_goals unfold FamilySide.Sparse On; decide +kernel

end Cube5.SPushCut

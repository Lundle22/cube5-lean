import Cube5.Network
import Cube5.Threat

namespace Cube5.Network
open Classical Hall
noncomputable section

variable {code : Word → Prop} {slots pool : List Cell} {allowed : Cell → Cell → Prop}

/-- For each slot, an agreement on all its lower-ranked alternative
    endpoints implies agreement on the original cell. -/
def Linked (code : Word → Prop) (slots : List Cell) (allowed : Cell → Cell → Prop)
    (level : Cell → Nat) : Prop := ∀ i ∈ slots, allowed i i ∧
  ∀ f g, code f → code g →
    (∀ j, allowed i j → level j < level i → f j = g j) → f i = g i

private def part (xs : List Cell) (P : Cell → Prop) := xs.filter fun i => decide (P i)
private theorem part_spec {xs : List Cell} {P : Cell → Prop} {i : Cell} :
    i ∈ part xs P ↔ i ∈ xs ∧ P i := by simp [part]

private theorem sizeCons (x : Cell) (xs : List Cell) (P : Cell → Prop) :
    count (x :: xs) P = count xs P + if P x then 1 else 0 := by
  by_cases h : P x <;> simp [count,h]

private theorem partition (xs : List Cell) (u v : Cell → Prop) :
    count xs (fun i => u i ∧ v i) + count xs (fun i => u i ∧ ¬ v i) = count xs u := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [sizeCons,sizeCons,sizeCons]
    by_cases h : u i <;> by_cases e : v i <;> simp [h,e] <;> omega

private theorem restrict (xs : List Cell) (a b : Cell → Prop)
    (sub : ∀ i, b i → a i) : count xs (fun i => a i ∧ b i) = count xs b := by
  have eq : (fun i => a i ∧ b i) = b := by
    funext i
    exact propext ⟨And.right,fun h => ⟨sub _ h,h⟩⟩
  rw [eq]

/-- Removing a set D of cells never breaks a matching when its cells
    can carry arbitrary independent bits under the local rules. -/
theorem match_free {level : Cell → Nat} (s : Linked code slots allowed level)
    (ns : slots.Nodup) (np : pool.Nodup) (included : slots ⊆ pool)
    (endpoints : ∀ i ∈ slots, ∀ j, allowed i j → j ∈ pool) (denied : Marks)
    (free : FreeOn code (pool.filter fun i => decide (denied i))) :
    ∃ f : Cell → Cell,
      (∀ i ∈ slots, f i ∈ pool ∧ allowed i (f i) ∧ ¬ denied (f i)) ∧
      ∀ i ∈ slots, ∀ j ∈ slots, f i = f j → i = j := by
  apply matching (edge := fun i j => allowed i j ∧ ¬ denied j) _ ns np
  intro S
  let A := fun i => i ∈ slots ∧ S i
  let N := neighbors slots allowed S
  let edge := fun i j => allowed i j ∧ ¬ denied j
  let border := part pool (fun i => N i ∧ ¬ A i)
  let lost := part pool (fun i => N i ∧ denied i)
  have sub (i : Cell) (h : A i) : N i := ⟨i,h.1,h.2,(s _ h.1).1⟩
  have outside : FreeOn code lost := by
    intro f
    obtain ⟨g,valid,same⟩ := free f
    refine ⟨g,valid,fun i hi => same i ?_⟩
    obtain ⟨p,test⟩ := part_spec.mp hi
    exact List.mem_filter.mpr ⟨p,decide_eq_true test.2⟩
  have det : Determines code border lost := by
    intro f g hf hg known
    have agree : ∀ i, N i → f i = g i := by
      intro i
      induction i using WellFounded.induction (measure level).wf with
      | h i ih =>
        intro reach
        by_cases selected : A i
        · obtain ⟨hi,si⟩ := selected
          refine (s _ hi).2 _ _ hf hg ?_
          intro j ij lt
          exact ih j lt ⟨i,hi,si,ij⟩
        have mem : i ∈ pool := by
          obtain ⟨j,hj,_,e⟩ := reach
          exact endpoints _ hj i e
        exact known i (part_spec.mpr ⟨mem,⟨reach,selected⟩⟩)
    exact fun i hi => agree i (part_spec.mp hi).2.1
  have cap : count pool (fun i => N i ∧ denied i) ≤ count pool (fun i => N i ∧ ¬ A i) :=
    room (np.filter _) outside det
  have one := partition pool N A
  rw [restrict pool N A sub] at one
  have two := partition pool N denied
  have selected : count slots S ≤ count pool A := by
    change (part slots S).length ≤ (part pool A).length
    refine cover_length (ns.filter _) ?_
    intro i hi
    have h := (part_spec (P := S)).mp hi
    exact (part_spec (P := A)).mpr ⟨included h.1,h⟩
  have eq : neighbors slots edge S = fun i => N i ∧ ¬ denied i := by
    funext i
    apply propext
    constructor
    · rintro ⟨j,hj,js,e,d⟩
      exact ⟨⟨j,hj,js,e⟩,d⟩
    · rintro ⟨⟨j,hj,js,e⟩,d⟩
      exact ⟨j,hj,js,e,d⟩
  change count slots S ≤ count pool (neighbors slots edge S)
  rw [eq]
  omega

end
end Cube5.Network

#print axioms Cube5.Network.match_free

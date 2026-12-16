import Cube5.FamilyLateLeaf
import Cube5.AxisNextOutside

namespace Cube5.SPush
open Packed FamilyLate Outside

/-- Each tree can lose at most one reserve cell to X. The remaining
    reserve cells repair the pair for every affected line. -/
def FitsBoard (base : List Cell) (bags : List (List Cell)) (xs : List Cell) : Prop :=
  (∀ p ∈ xs, p ∈ bags.flatten ∨ p ∈ base) ∧ ∀ b ∈ bags, Sparse b (On xs)

def Receives (base ys : List Cell) (bags : List (List Cell)) : Prop :=
  ∀ xs, FitsBoard base bags xs →
    ∃ z, z ∉ xs ∧ z ∉ ys ∧ Safe (On xs) (On (z :: ys))

-- These checks use the same forest validation as FamilyLate.leaf.
variable {up : Cell → Cell} {xs ys fixed : List Cell} {ts : List Tree} {ps : List Pair}

private theorem linked_of_chain {r : Cell} (ok : chain up r xs = true)
    (nd : (r :: xs).Nodup) : linked up r xs := by
  induction xs with
  | nil => trivial
  | cons p ps ih =>
    rw [chain, Bool.and_eq_true, lineMask_spec] at ok
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd
    refine ⟨?_, ok.1, ih ok.2 (List.nodup_cons.mpr ⟨nd.1.2, nd.2.2⟩)⟩
    intro h
    exact (List.mem_cons.mp h).elim (fun e => nd.1.1 e.symm) nd.2.1

private theorem forest_of_chain (nd : (reserve ts).Nodup)
    (all : ∀ t ∈ ts, chain up t.root t.slots = true) : Forest up ts := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    change (t.room ++ reserve ts).Nodup at nd
    obtain ⟨first, rest, apart⟩ := List.pairwise_append.mp nd
    exact ⟨linked_of_chain (all _ List.mem_cons_self) first,
      fun p hp h => apart _ hp _ h rfl,
      ih rest (fun t ht => all t (List.mem_cons_of_mem _ ht))⟩

private theorem layout_of_pairs (nd : (ps.flatMap ends).Nodup)
    (all : ∀ p ∈ ps.flatMap ends, p ∈ xs) : Layout up ps xs := by
  induction ps with
  | nil => exact ⟨by simp,by simp,by simp⟩
  | cons t ps ih =>
    rw [List.flatMap_cons] at nd all
    obtain ⟨first, rest, apart⟩ := List.pairwise_append.mp nd
    have old := ih rest (fun p h => all p (List.mem_append.mpr (.inr h)))
    refine ⟨?_, fun r hr i hi => all i (by rw [← List.flatMap_cons]; exact List.mem_flatMap.mpr ⟨r,hr,hi⟩), ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | h
      · simpa [ends] using first
      exact old.distinct _ h
    · intro r hr u hu i hi hj
      rcases List.mem_cons.mp hr with rfl | h <;> rcases List.mem_cons.mp hu with rfl | k
      · rfl
      · exact False.elim (apart _ hi _ (List.mem_flatMap.mpr ⟨_,k,hj⟩) rfl)
      · exact False.elim (apart _ hj _ (List.mem_flatMap.mpr ⟨_,h,hi⟩) rfl)
      · exact old.unique _ h _ k _ hi hj

private theorem dense_ok {test : Nat → Nat → Bool} {zs : List TileStamp} {s e : Nat}
    (initial : Solid s e) (check : dense test zs s e = true) :
    ∃ u v, Solid u v ∧ test u v = true := by
  induction zs generalizing s e with
  | nil => exact ⟨s,e,initial,check⟩
  | cons t more ih =>
    rw [dense, Bool.and_eq_true, beq_iff_eq] at check
    exact ih (initial.join t.proof check.1) check.2

private theorem room_mem {p : Cell} (h : p ∈ (branches ts).flatten) : p ∈ reserve ts := by
  simpa [reserve, branches, List.flatMap_def] using h

theorem leaf (xs ys : List Cell) (z : Cell) (tiles : List TileStamp)
    (up : Cell → Cell) (ts : List Tree) (fixed : List Cell) (ps : List Pair)
    (test : leafTest xs ys z tiles up ts fixed ps = true) : Receives xs ys (branches ts) := by
  unfold leafTest checkTrees checkPairs at test
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, lineMask_spec, Bool.not_eq_true] at test
  obtain ⟨⟨⟨⟨⟨⟨uniqueT, walk⟩, uniqueP, inside⟩, fresh⟩, dis⟩, apart⟩, covered⟩ := test
  have forest := forest_of_chain (unique_sound uniqueT) walk
  have layout : Layout up ps (slots ts ++ fixed) := layout_of_pairs (unique_sound uniqueP) inside
  obtain ⟨s,e,proof,good⟩ := dense_ok Solid.empty covered
  simp only [Bool.and_eq_true, beq_iff_eq] at good
  have clear (i : Cell) (h : i ∈ reserve ts ++ fixed ++ xs) : ¬ (Bit s i ∨ i ∈ z :: ys) := by
    intro bad
    apply separate good.1 i ((lineMask_spec _ _).mpr h)
    rw [Bit, Nat.testBit_or, Bool.or_eq_true, lineMask_spec]; exact bad
  intro a attack
  have subset (i : Cell) (h : i ∈ a) : i ∈ reserve ts ++ fixed ++ xs := by
    apply List.mem_append.mpr
    exact (attack.1 i h).imp_left (fun m => List.mem_append.mpr (.inl (room_mem m)))
  have split (i : Cell) (m : i ∈ reserve ts) : i ∉ fixed := fun h =>
    separate dis i ((lineMask_spec _ _).mpr m) ((lineMask_spec _ _).mpr h)
  have avoids (i : Cell) (m : i ∈ reserve ts ++ fixed) : i ∉ xs := fun h =>
    separate apart i ((lineMask_spec _ _).mpr m) ((lineMask_spec _ _).mpr h)
  have still (i : Cell) (m : i ∈ fixed) : ¬ On a i := by
    intro h
    exact (attack.1 i h).elim (fun k => split i (room_mem k) m)
      (avoids _ (List.mem_append.mpr (.inr m)))
  have base : Fits up fixed fixed (On a) :=
    ⟨id, fun i m => ⟨m, still _ m, .inl rfl⟩, fun _ _ _ _ h => h⟩
  have move := forest.fits (a := On a) (fun t ht =>
    attack.2 _ (List.mem_map.mpr ⟨t,ht,rfl⟩))
  refine ⟨z, fun h => clear _ (subset _ h) (.inr List.mem_cons_self),
    fun h => by simp [(lineMask_spec z ys).mpr h] at fresh, ?_⟩
  apply layout.safe (move.join base split) proof _ _ good.2
  · have neg {v : Bool} (h : ¬ v = true) : v = false := by
      cases v
      · rfl
      · exact False.elim (h rfl)
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, show Nat.testBit 0 k = false by simp]
    by_cases range : k < 125
    · let i := (⟨k,range⟩ : Cell)
      change ((lineMask a).testBit i.val && (s ||| lineMask (z :: ys)).testBit i.val) = false
      by_cases h : i ∈ a
      · have none := separate good.1 i ((lineMask_spec _ _).mpr (subset i h))
        unfold Bit at none
        rw [neg none, Bool.and_false]
      · rw [neg (fun m => h ((lineMask_spec i a).mp m)), Bool.false_and]
    · have high (u : List Cell) : (lineMask u).testBit k = false := by
        induction u with
        | nil => simp [lineMask]
        | cons y u ih =>
          have diff : y.val ≠ k := by omega
          simp [lineMask,Nat.testBit_or, Nat.testBit_two_pow,diff,ih]
      simp [high]
  · exact fun i m bad => clear i (List.mem_append.mpr (.inl m)) (.inl bad)


abbrev Recipe := List (List Cell)
abbrev Works (r : Recipe) := Receives [93] [31,124,0,62] r

def Valid (rs : List Recipe) : Prop :=
  ∀ r ∈ rs, Works r

theorem empty : Valid [] := by simp [Valid]

theorem cons {r : Recipe} {rs : List Recipe} (first : Works r) (rest : Valid rs) :
    Valid (r :: rs) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | h
  · exact first
  · exact rest _ h

theorem append {rs ts : List Recipe} (left : Valid rs) (right : Valid ts) :
    Valid (rs ++ ts) :=
  fun r h => (List.mem_append.mp h).elim (left r) (right r)

def Covered (rs : List Recipe) (a : Marks) : Prop :=
  ∃ f g xs, LineAutomorphism f g ∧ full ∘ f = full ∧ a ∘ g = On xs ∧
    ∃ r ∈ rs, FitsBoard [93] r xs

theorem answer {rs : List Recipe} (valid : Valid rs) {a : Marks} (h : Covered rs a) :
    Delay.Answer a full := by
  obtain ⟨f,g,xs,iso,fixed,eq,r,hr,fit⟩ := h
  obtain ⟨q,unused,fresh,safe⟩ := valid _ hr xs fit
  have same : full = On [31,124,0,62] := put_on [124,0,62] 31
  have free : Free (a ∘ g) full q := by rw [eq,same]; exact ⟨unused,fresh⟩
  have proof : Safe (a ∘ g) (Put full q) := by rw [eq,same,put_on]; exact safe
  have back : (a ∘ g) ∘ f = a := by
    funext p
    simp only [Function.comp_apply,iso.left]
  refine .inr ⟨g q,⟨free.1,?_⟩,?_⟩
  · intro old
    have t := congrFun fixed (g q)
    rw [Function.comp_apply,iso.right] at t
    exact free.2 (t.symm ▸ old)
  · have next := proof.relabel iso
    rw [back] at next
    rw [← fixed,iso.put,iso.right]
    exact next

end Cube5.SPush

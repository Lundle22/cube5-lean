import Cube5.FamilyLate
import Cube5.TileStamp

namespace Cube5.FamilyLate
open Packed

def parent (w : Nat) (p : Cell) : Cell :=
  let j := (w >>> (7*p.val)) &&& 127
  if j == 0 then p else ⟨(j-1)%125, Nat.mod_lt _ (by decide)⟩

def branches (ts : List Tree) := ts.map Tree.room

def chain (up : Cell → Cell) (root : Cell) : List Cell → Bool
  | [] => true
  | p :: ps => (lineMask (root::ps)).testBit (up p).val && chain up root ps

def checkTrees (up : Cell → Cell) (ts : List Tree) :=
  unique (reserve ts) && ts.all fun t => chain up t.root t.slots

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

def checkPairs (ps : List Pair) (domain : List Cell) : Bool :=
  let all := ps.flatMap ends
  unique all && all.all fun p => (lineMask domain).testBit p.val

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

def dense (test : Nat → Nat → Bool) : List TileStamp → Nat → Nat → Bool
  | [], s, e => test s e
  | t :: more, s, e => (s &&& t.support == 0) &&
      dense test more (s ||| t.support) (e ||| t.covered)

private theorem dense_ok {test : Nat → Nat → Bool} {zs : List TileStamp} {s e : Nat}
    (initial : Solid s e) (check : dense test zs s e = true) :
    ∃ u v, Solid u v ∧ test u v = true := by
  induction zs generalizing s e with
  | nil => exact ⟨s,e,initial,check⟩
  | cons t more ih =>
    rw [dense, Bool.and_eq_true, beq_iff_eq] at check
    exact ih (initial.join t.proof check.1) check.2

def leafTest (xs ys : List Cell) (z : Cell) (tiles : List TileStamp)
    (up : Cell → Cell) (ts : List Tree) (fixed : List Cell) (ps : List Pair) : Bool :=
  checkTrees up ts && checkPairs ps (slots ts ++ fixed) && !((lineMask ys).testBit z.val) &&
    (lineMask (reserve ts) &&& lineMask fixed == 0) &&
    (lineMask (reserve ts ++ fixed) &&& lineMask xs == 0) &&
    dense (fun s e =>
      (lineMask (reserve ts ++ fixed ++ xs) &&& (s ||| lineMask (z :: ys)) == 0) &&
      (blocked (z :: ys) ||| e ||| matched (ps.map (scope up)) == 2^109 - 1)) tiles 0 0

private theorem room_mem {p : Cell} (h : p ∈ (branches ts).flatten) : p ∈ reserve ts := by
  simpa [reserve, branches, List.flatMap_def] using h

theorem leaf (xs ys : List Cell) (z : Cell) (tiles : List TileStamp)
    (up : Cell → Cell) (ts : List Tree) (fixed : List Cell) (ps : List Pair)
    (test : leafTest xs ys z tiles up ts fixed ps = true) : Triple xs ys (branches ts) := by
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
  intro p q r attack
  have subset (i : Cell) (h : i ∈ r :: q :: p :: xs) : i ∈ reserve ts ++ fixed ++ xs := by
    rcases List.mem_cons.mp h with e | h
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (e.symm ▸ room_mem attack.2.2.1))))
    rcases List.mem_cons.mp h with e | h
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (e.symm ▸ room_mem attack.2.1))))
    rcases List.mem_cons.mp h with e | h
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (e.symm ▸ room_mem attack.1))))
    exact List.mem_append.mpr (.inr h)
  have split (i : Cell) (m : i ∈ reserve ts) : i ∉ fixed := fun h =>
    separate dis i ((lineMask_spec _ _).mpr m) ((lineMask_spec _ _).mpr h)
  have avoids (i : Cell) (m : i ∈ reserve ts ++ fixed) : i ∉ xs := fun h =>
    separate apart i ((lineMask_spec _ _).mpr m) ((lineMask_spec _ _).mpr h)
  have still (i : Cell) (m : i ∈ fixed) : ¬ On (r :: q :: p :: xs) i := by
    intro a
    rcases List.mem_cons.mp a with e | a
    · exact split _ (room_mem attack.2.2.1) (e ▸ m)
    rcases List.mem_cons.mp a with e | a
    · exact split _ (room_mem attack.2.1) (e ▸ m)
    rcases List.mem_cons.mp a with e | a
    · exact split _ (room_mem attack.1) (e ▸ m)
    exact avoids _ (List.mem_append.mpr (.inr m)) a
  have base : Fits up fixed fixed (On (r :: q :: p :: xs)) :=
    ⟨id, fun i m => ⟨m, still _ m, .inl rfl⟩, fun _ _ _ _ h => h⟩
  have move := forest.fits (a := On (r :: q :: p :: xs)) (fun t ht =>
    attack.thin (List.mem_map.mpr ⟨t,ht,rfl⟩)
      (fun i hi => avoids i (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨t,ht,hi⟩)))))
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
      change ((lineMask (r :: q :: p :: xs)).testBit i.val && (s ||| lineMask (z :: ys)).testBit i.val) = false
      by_cases h : i ∈ r :: q :: p :: xs
      · have none := separate good.1 i ((lineMask_spec _ _).mpr (subset i h))
        unfold Bit at none
        rw [neg none, Bool.and_false]
      · rw [neg (fun m => h ((lineMask_spec i (r :: q :: p :: xs)).mp m)), Bool.false_and]
    · have high (u : List Cell) : (lineMask u).testBit k = false := by
        induction u with
        | nil => simp [lineMask]
        | cons y u ih =>
          have diff : y.val ≠ k := by omega
          simp [lineMask,Nat.testBit_or, Nat.testBit_two_pow,diff,ih]
      simp [high]
  · exact fun i m bad => clear i (List.mem_append.mpr (.inl m)) (.inl bad)

end Cube5.FamilyLate

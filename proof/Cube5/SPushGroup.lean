import Cube5.SPushCore

namespace Cube5.SPush
open Packed FamilyLate

/-- A response group has a fixed X4 and a list of possible X5 moves.
Every move in the list must avoid all trees used by X4. -/
def Group (r : Recipe) (xs pool : List Cell) : Prop :=
  xs ⊆ 93 :: r.flatten ∧ pool ⊆ r.flatten ∧
    ∀ b ∈ r, ∀ u ∈ xs, u ∈ b →
      (∀ v ∈ xs, v ∈ b → v = u) ∧ (∀ p ∈ pool, p ∉ b)

theorem Group.member {r : Recipe} {xs pool : List Cell} (ok : Group r xs pool)
    {p : Cell} (hp : p ∈ pool) : FitsBoard [93] r (p :: xs) := by
  constructor
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · exact .inl (ok.2.1 hp)
    rcases List.mem_cons.mp (ok.1 h) with e | m
    · exact .inr (List.mem_singleton.mpr e)
    · exact .inl m
  · intro b hb
    by_cases occupied : ∃ u ∈ xs, u ∈ b
    · obtain ⟨u,hx,hu⟩ := occupied
      have has := ok.2.2 b hb u hx hu
      refine ⟨u, ?_⟩
      intro i hi hit
      rcases List.mem_cons.mp hit with rfl | h
      · exact False.elim (has.2 i hp hi)
      · exact has.1 i h hi
    · refine ⟨p, ?_⟩
      intro i hi hit
      exact (List.mem_cons.mp hit).resolve_right (fun h => occupied ⟨i,h,hi⟩)

abbrev marks : List Cell := [31,124,0,62]

theorem group {r : Recipe} {f g : Cell → Cell}
    (ok : Works r) (xs pool : List Cell) (iso : LineAutomorphism f g)
    (check : (∀ y ∈ marks, f y ∈ marks ∧ g y ∈ marks) ∧
      Group r (xs.map f) (pool.map f)) : Branches xs marks (lineMask pool) := by
  intro p bit
  have hp : f p ∈ pool.map f := List.mem_map.mpr ⟨p, (lineMask_spec p pool).mp bit, rfl⟩
  obtain ⟨q,unused,fresh,safe⟩ := ok _ (check.2.member hp)
  have back : On (f p :: xs.map f) ∘ f = On (p :: xs) := by
    rw [← List.map_cons]
    funext i
    apply propext
    change f i ∈ (p :: xs).map f ↔ i ∈ p :: xs
    constructor
    · intro hi
      obtain ⟨j,hj,e⟩ := List.mem_map.mp hi
      have eq := congrArg g e
      rw [iso.left,iso.left] at eq
      exact eq ▸ hj
    · exact fun hi => List.mem_map.mpr ⟨i,hi,rfl⟩
  have fixed : On marks ∘ f = On marks := by
    funext i
    apply propext
    change f i ∈ marks ↔ i ∈ marks
    constructor
    · intro hi
      exact iso.left i ▸ (check.1 _ hi).2
    · exact fun hi => (check.1 _ hi).1
  refine ⟨g q, ?_, ?_, ?_⟩
  · intro h
    have h' : On (f p :: xs.map f) (f (g q)) := by
      change (On (f p :: xs.map f) ∘ f) (g q)
      rw [back]
      exact h
    rw [iso.right] at h'
    exact unused h'
  · intro h
    exact fresh (iso.right q ▸ (check.1 _ h).1)
  · have next := safe.relabel iso
    rw [back] at next
    rw [← put_on marks (g q), ← fixed, iso.put, iso.right, put_on]
    exact next

def groupTest (r : Recipe) (xs pool : List Cell) : Bool :=
  xs.all (fun p => (lineMask (93 :: r.flatten)).testBit p.val) &&
  pool.all (fun p => (lineMask r.flatten).testBit p.val) &&
  r.all fun b => xs.all fun u =>
    !((lineMask b).testBit u.val) ||
    ((xs.all fun v => !((lineMask b).testBit v.val) || v == u) &&
      (pool.all fun p => !((lineMask b).testBit p.val)))

theorem groupTest_ok {r : Recipe} {xs pool : List Cell}
    (ok : groupTest r xs pool = true) : Group r xs pool := by
  have flip (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [groupTest,Bool.and_eq_true,List.all_eq_true,lineMask_spec,Bool.or_eq_true,
    flip,beq_iff_eq] at ok
  refine ⟨fun _ h => ok.1.1 _ h, fun _ h => ok.1.2 _ h, ?_⟩
  intro b hb u hu occupied
  have free := (ok.2 b hb u hu).resolve_left (not_not_intro occupied)
  exact ⟨fun v hv h => (free.1 v hv).resolve_left (not_not_intro h), free.2⟩

theorem checkedGroup {r : Recipe} {f g : Cell → Cell}
    (ok : Works r) (xs pool : List Cell) (iso : LineAutomorphism f g)
    (a p : List Cell)
    (test : (∀ y ∈ marks, f y ∈ marks ∧ g y ∈ marks) ∧
      xs.map f = a ∧ pool.map f = p ∧ groupTest r a p = true) :
    Branches xs marks (lineMask pool) := by
  apply group ok _ _ iso
  refine ⟨test.1,?_⟩
  rw [test.2.1, test.2.2.1]
  exact groupTest_ok test.2.2.2

end Cube5.SPush

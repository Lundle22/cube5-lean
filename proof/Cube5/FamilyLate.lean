import Cube5.Pools

namespace Cube5.FamilyLate
open Packed

/-- A reserve tree consists of an unallocated root and the cells currently
assigned to lines. An assigned cell may move to its parent on the same line. -/
structure Tree where
  root : Cell
  slots : List Cell

def Tree.room (t : Tree) := t.root :: t.slots

def linked (up : Cell → Cell) (root : Cell) : List Cell → Prop
  | [] => True
  | p :: ps => p ∉ root :: ps ∧ up p ∈ root :: ps ∧ linked up root ps

def Sparse (xs : List Cell) (a : Marks) : Prop :=
  ∃ p, ∀ i ∈ xs, a i → i = p

def Fits (up : Cell → Cell) (xs room : List Cell) (a : Marks) : Prop :=
  ∃ f : Cell → Cell,
    (∀ p ∈ xs, f p ∈ room ∧ ¬ a (f p) ∧ (f p = p ∨ f p = up p)) ∧
    (∀ p ∈ xs, ∀ q ∈ xs, f p = f q → p = q)

variable {up : Cell → Cell} {xs ys space room : List Cell} {a : Marks}

theorem Fits.join (left : Fits up xs space a) (right : Fits up ys room a)
    (apart : ∀ p ∈ space, p ∉ room) :
    Fits up (xs ++ ys) (space ++ room) a := by
  obtain ⟨f, move, uniq⟩ := left
  obtain ⟨g, next, inj⟩ := right
  let h := fun p => if p ∈ xs then f p else g p
  have L (p : Cell) (hp : p ∈ xs) : h p = f p := if_pos hp
  have R (p : Cell) (hp : p ∉ xs) : h p = g p := if_neg hp
  refine ⟨h, ?_, ?_⟩
  · intro p hp
    by_cases hit : p ∈ xs
    · rw [L p hit]
      exact ⟨List.mem_append.mpr (.inl (move p hit).1), (move p hit).2⟩
    · rw [R p hit]
      obtain ⟨m, n⟩ := next p ((List.mem_append.mp hp).resolve_left hit)
      exact ⟨List.mem_append.mpr (.inr m), n⟩
  · intro p hp q hq eq
    by_cases l : p ∈ xs <;> by_cases r : q ∈ xs
    · exact uniq p l q r (by rwa [L p l, L q r] at eq)
    · rw [L p l, R q r] at eq
      exact False.elim (apart _ (move p l).1 (eq.symm ▸ (next q ((List.mem_append.mp hq).resolve_left r)).1))
    · rw [R p l, L q r] at eq
      exact False.elim (apart _ (move q r).1 (eq ▸ (next p ((List.mem_append.mp hp).resolve_left l)).1))
    · rw [R p l, R q r] at eq
      exact inj p ((List.mem_append.mp hp).resolve_left l) q ((List.mem_append.mp hq).resolve_left r) eq

theorem shift {root : Cell} (tree : linked up root xs)
    (thin : Sparse (root :: xs) a) : Fits up xs (root :: xs) a := by
  induction xs generalizing a with
  | nil => exact ⟨id, by simp, by simp⟩
  | cons p ps ih =>
    obtain ⟨fresh, parent, old⟩ := tree
    let rest := root :: ps
    have embed (q : Cell) (hq : q ∈ rest) : q ∈ root :: p :: ps := by
      rcases List.mem_cons.mp hq with e | h
      · exact List.mem_cons.mpr (.inl e)
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    obtain ⟨z, hz⟩ := thin
    let hit := Classical.propDecidable (a p)
    letI : Decidable (a p) := hit
    let d := if a p then up p else p
    let avoid : Marks := fun i => a i ∨ i = d
    have good : Sparse rest avoid := by
      by_cases taken : a p
      · refine ⟨d, fun i hi t => ?_⟩
        exact t.resolve_left fun ti => fresh ((hz _ (embed _ hi) ti).trans
          (hz _ (by simp) taken).symm ▸ hi)
      · refine ⟨z, fun i hi t => ?_⟩
        rcases t with h | e
        · exact hz i (embed _ hi) h
        · have eq : i = p := e.trans (if_neg taken)
          exact False.elim (fresh (eq ▸ hi))
    have clear : ¬ a d := by
      intro h
      by_cases taken : a p
      · have eq : up p = p := (hz _ (embed _ parent) (by rwa [show d = up p from if_pos taken] at h)).trans
          (hz _ (by simp) taken).symm
        exact fresh (eq ▸ parent)
      · exact taken (by rwa [show d = p from if_neg taken] at h)
    obtain ⟨f, move, inj⟩ := ih old good
    let g := fun q => if q = p then d else f q
    have away (i : Cell) (hi : i ∈ ps) : g i = f i :=
      if_neg fun (e : i = p) => fresh (List.mem_cons.mpr (.inr (e ▸ hi)))
    have atP : g p = d := if_pos rfl
    refine ⟨g, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | h
      · rw [atP]
        refine ⟨?_, clear, ?_⟩
        · unfold d
          split
          · exact embed _ parent
          · simp
        · unfold d
          split <;> simp
      · rw [away q h]
        exact ⟨embed _ (move _ h).1, fun t => (move _ h).2.1 (.inl t), (move _ h).2.2⟩
    · intro i hi j hj e
      rcases List.mem_cons.mp hi with rfl | h <;> rcases List.mem_cons.mp hj with rfl | k
      · rfl
      · rw [atP, away j k] at e
        exact False.elim ((move j k).2.1 (.inr e.symm))
      · rw [away i h, atP] at e
        exact False.elim ((move i h).2.1 (.inr e))
      · rw [away i h, away j k] at e
        exact inj i h j k e


def slots (ts : List Tree) := ts.flatMap Tree.slots
def reserve (ts : List Tree) := ts.flatMap Tree.room

def Forest (up : Cell → Cell) : List Tree → Prop
  | [] => True
  | t :: ts => linked up t.root t.slots ∧
      (∀ i ∈ t.room, i ∉ reserve ts) ∧ Forest up ts

theorem Forest.fits {ts : List Tree} (good : Forest up ts)
    (thin : ∀ t ∈ ts, Sparse t.room a) :
    Fits up (slots ts) (reserve ts) a := by
  induction ts with
  | nil => exact ⟨id, by simp [slots], by simp [slots]⟩
  | cons t ts ih =>
    obtain ⟨h, apart, rest⟩ := good
    simpa only [slots, reserve, List.flatMap_cons] using
      (shift h (thin _ List.mem_cons_self)).join
        (ih rest (fun x m => thin _ (List.mem_cons_of_mem _ m))) apart

abbrev Pair := Cell × Cell

def ends (r : Pair) := [r.1,r.2]
def scope (up : Cell → Cell) (r : Pair) := [r.1,up r.1,r.2,up r.2]

/-- The checker need only establish incidence for the original pair and its
two possible replacements, then verify each reserve tree once. -/
structure Layout (up : Cell → Cell) (ps : List Pair) (domain : List Cell) : Prop where
  distinct : ∀ r ∈ ps, r.1 ≠ r.2
  supported : ∀ r ∈ ps, ∀ i ∈ ends r, i ∈ domain
  unique : ∀ r ∈ ps, ∀ u ∈ ps, ∀ i ∈ ends r, i ∈ ends u → r = u

private theorem pair_use {f : Cell → Cell} {r : Pair} {i : Cell}
    (h : Uses [[f r.1, f r.2]] i) : ∃ p ∈ ends r, f p = i := by
  obtain ⟨u, hu, hi⟩ := h
  simp only [List.mem_singleton] at hu
  subst u
  rcases List.mem_cons.mp hi with e | e
  · exact ⟨_, List.mem_cons_self, e.symm⟩
  · exact ⟨r.2, by simp [ends], (List.mem_singleton.mp e).symm⟩

variable {s e : Nat} {ps : List Pair}

/-- Combine movable pairs with any fixed local strategies. No winning line
or solution branch is discarded by choosing the pairs after seeing X. -/
theorem Layout.safe (plan : Layout up ps space)
    (flex : Fits up space room (On xs))
    (dense : Solid s e)
    (clear : lineMask xs &&& (s ||| lineMask ys) = 0)
    (apart : ∀ p ∈ room, ¬ Bit s p)
    (done : blocked ys ||| e ||| matched (ps.map (scope up)) = 2^109 - 1) :
    Safe (On xs) (On ys) := by
  obtain ⟨f, allowed, inj⟩ := flex
  obtain ⟨ι, g, guarded, held, uniq, hits⟩ := dense
  have free (i : Cell) (hi : On xs i) : ¬ (Bit s i ∨ On ys i) := by
    intro h
    apply separate clear i ((lineMask_spec _ _).mpr hi)
    rw [Bit, Nat.testBit_or, Bool.or_eq_true, lineMask_spec]
    exact h
  let P := {r : Pair // r ∈ ps}
  let row : P → Targets := fun r => [[f r.val.1, f r.val.2]]
  have which (r : P) (i : Cell) (h : Uses (row r) i) : ∃ p ∈ ends r.val, f p = i :=
    pair_use h
  have reserved (r : P) (i : Cell) (h : Uses (row r) i) : i ∈ room ∧ ¬ On xs i := by
    obtain ⟨p, hp, rfl⟩ := which r i h
    have m := allowed p (plan.supported _ r.property _ hp)
    exact ⟨m.1, m.2.1⟩
  have cover : LocalCover (Sum.elim g row) (On xs) (On ys) := by
    refine ⟨fun i h k => free i h (.inr k), ?_, ?_, ?_, ?_⟩
    · rintro (i|r)
      · exact guarded i
      · apply Guarded.pair
        intro h
        exact plan.distinct _ r.property (inj _ (plan.supported _ r.property _ List.mem_cons_self)
          _ (plan.supported _ r.property r.val.2 (by simp [ends])) h)
    · rintro (i|r) p hp
      · exact fun t => free p t (.inl (held i p hp))
      · exact (reserved r p hp).2
    · rintro (i|r) (j|u) p hp hq
      · exact congrArg Sum.inl (uniq i j p hp hq)
      · exact False.elim (apart _ (reserved u p hq).1 (held i p hp))
      · exact False.elim (apart _ (reserved r p hp).1 (held j p hq))
      · obtain ⟨x, hx, a⟩ := which r p hp
        obtain ⟨y, hy, b⟩ := which u p hq
        have same := inj _ (plan.supported _ r.property _ hx)
          _ (plan.supported _ u.property _ hy) (a.trans b.symm)
        subst y
        exact congrArg Sum.inr (Subtype.ext (plan.unique _ r.property _ u.property _ hx hy))
    · intro l hl
      obtain ⟨k, idx⟩ := indexed l hl
      have full : (blocked ys ||| e ||| matched (ps.map (scope up))).testBit k = true := by
        rw [done, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true idx.1
      simp only [Nat.testBit_or, Bool.or_eq_true] at full
      rcases full with (blockedLine | saved) | movable
      · exact Or.inl (blocked_hit idx blockedLine)
      · obtain ⟨i, hi⟩ := hits l k idx saved
        exact Or.inr ⟨.inl i, hi⟩
      · obtain ⟨t, ht, sub⟩ := match_hit idx movable
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
        refine Or.inr ⟨.inr ⟨r,hr⟩, [f r.1, f r.2], List.mem_cons_self, ?_⟩
        intro i hi
        apply sub
        rcases List.mem_cons.mp hi with eq | eq
        · have h := (allowed r.1 (plan.supported _ hr _ List.mem_cons_self)).2.2
          rcases h with h | h <;> simp [scope, eq, h]
        · have h := (allowed r.2 (plan.supported _ hr _ (by simp [ends]))).2.2
          rw [List.mem_singleton] at eq
          rcases h with h | h <;> simp [scope, eq, h]
  exact cover.safe


def Three (bags : List (List Cell)) (p q r : Cell) : Prop :=
  p ∈ bags.flatten ∧ q ∈ bags.flatten ∧ r ∈ bags.flatten ∧
    ∀ b ∈ bags, (p ∈ b → q ∉ b ∧ r ∉ b) ∧ (q ∈ b → r ∉ b)

def Triple (xs ys : List Cell) (bags : List (List Cell)) : Prop :=
  ∀ p q r, Three bags p q r → ∃ z, z ∉ r :: q :: p :: xs ∧ z ∉ ys ∧
    Safe (On (r :: q :: p :: xs)) (On (z :: ys))

theorem Three.thin {bags : List (List Cell)} {p q r : Cell}
    (ok : Three bags p q r) {b : List Cell} (hb : b ∈ bags)
    (fresh : ∀ i ∈ b, i ∉ xs) : Sparse b (On (r :: q :: p :: xs)) := by
  have d := ok.2.2.2 b hb
  by_cases used : p ∈ b
  · refine ⟨p, fun i hi ha => ?_⟩
    rcases List.mem_cons.mp ha with e | h
    · exact False.elim ((d.1 used).2 (e ▸ hi))
    rcases List.mem_cons.mp h with e | h
    · exact False.elim ((d.1 used).1 (e ▸ hi))
    exact (List.mem_cons.mp h).resolve_right (fresh _ hi)
  by_cases take : q ∈ b
  · refine ⟨q, fun i hi ha => ?_⟩
    rcases List.mem_cons.mp ha with e | h
    · exact False.elim (d.2 take (e ▸ hi))
    rcases List.mem_cons.mp h with e | h
    · exact e
    exact False.elim (used (((List.mem_cons.mp h).resolve_right (fresh _ hi)) ▸ hi))
  refine ⟨r, fun i hi ha => ?_⟩
  rcases List.mem_cons.mp ha with e | h
  · exact e
  rcases List.mem_cons.mp h with e | h
  · exact False.elim (take (e ▸ hi))
  exact False.elim (used (((List.mem_cons.mp h).resolve_right (fresh _ hi)) ▸ hi))

end Cube5.FamilyLate

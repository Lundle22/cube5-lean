import Cube5.SPushCore

namespace Cube5.SPush.Flex
open Packed FamilyLate Outside

/- A reserve can supply a replacement inside a certified local strategy,
   including strategies that defend more than one line. Both the original
   and replacement cell must lie on each affected line. -/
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

private theorem map_injective (f : Nat → Cell) {ns : List Nat}
    (clean : (ns.map f).Nodup) (x : Nat) (hx : x ∈ ns) (y : Nat) (hy : y ∈ ns)
    (eq : f x = f y) : x = y := by
  induction ns with
  | nil => simp at hx
  | cons z ns ih =>
    rw [List.map_cons, List.nodup_cons] at clean
    rcases List.mem_cons.mp hx with rfl | a <;> rcases List.mem_cons.mp hy with rfl | b
    · rfl
    · exact False.elim (clean.1 (List.mem_map.mpr ⟨y, b, eq.symm⟩))
    · exact False.elim (clean.1 (List.mem_map.mpr ⟨x, a, eq⟩))
    · exact ih clean.2 a b

private theorem validWord (lib : Library) (word : Nat)
    (nd : (Packed.slots lib word).Nodup) : Guarded (placed lib word) ∧
    ∀ p, Uses (placed lib word) p → p ∈ Packed.slots lib word := by
  let i := word &&& 1023
  have inj (p : Cell) (hp : Uses (lib.get i) p) (q : Cell) (hq : Uses (lib.get i) q)
      (eq : pick word p.val = pick word q.val) : p = q := by
    have nodup := nd
    unfold Packed.slots at nodup
    have inj' := map_injective (pick word) nodup
    exact Fin.ext (inj' _ (List.mem_range.mpr (lib.bounds i p hp))
      _ (List.mem_range.mpr (lib.bounds i q hq)) eq)
  refine ⟨(lib.proofs i).relabel (fun p => pick word p.val) inj, ?_⟩
  rintro p ⟨t, ht, hp⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr
    ⟨q.val, List.mem_range.mpr (lib.bounds i q ⟨s, hs, hq⟩), rfl⟩


private theorem distinct {ws : List Nat} (ok : (ws.flatMap (Packed.slots catalog)).Nodup) :
    (∀ w ∈ ws, (Packed.slots catalog w).Nodup) ∧
    ∀ u ∈ ws, ∀ v ∈ ws, ∀ p ∈ Packed.slots catalog u, p ∈ Packed.slots catalog v → u = v := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatMap_cons] at ok
    obtain ⟨first,rest,apart⟩ := List.pairwise_append.mp ok
    obtain ⟨valid,dis⟩ := ih rest
    constructor
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | h
      · exact first
      · exact valid u h
    · intro u hu v hv p hp hq
      rcases List.mem_cons.mp hu with rfl | h <;> rcases List.mem_cons.mp hv with rfl | k
      · rfl
      · exact False.elim (apart _ hp _ (List.mem_flatMap.mpr ⟨_,k,hq⟩) rfl)
      · exact False.elim (apart _ hq _ (List.mem_flatMap.mpr ⟨_,h,hp⟩) rfl)
      · exact dis _ h _ k _ hp hq

def expanded (up : Cell → Cell) (ws : List Nat) : Targets :=
  (ws.flatMap (placed catalog)).map fun t => t ++ t.map up

private theorem adapt {ws : List Nat} {domain room : List Cell}
    (ok : (ws.flatMap (Packed.slots catalog)).Nodup)
    (included : ∀ p ∈ ws.flatMap (Packed.slots catalog), p ∈ domain)
    (flex : Fits up domain room (On xs))
    (apart : ∀ p ∈ xs, p ∉ ys)
    (coverage : blocked ys ||| matched (expanded up ws) = 2^109 - 1) :
    Safe (On xs) (On ys) := by
  obtain ⟨f,allowed,inj⟩ := flex
  obtain ⟨valid,dis⟩ := distinct ok
  let W := {w : Nat // w ∈ ws}
  let gs := fun w : W => (placed catalog w.val).map fun t => t.map f
  have original (w : W) := validWord catalog w.val (valid _ w.property)
  have inside (w : W) (p : Cell) (h : Uses (placed catalog w.val) p) : p ∈ domain :=
    included _ (List.mem_flatMap.mpr ⟨_,w.property,(original w).2 _ h⟩)
  have back (w : W) (p : Cell) (hp : Uses (gs w) p) :
      ∃ i, Uses (placed catalog w.val) i ∧ f i = p := by
    obtain ⟨t,ht,mem⟩ := hp
    obtain ⟨t,orig,rfl⟩ := List.mem_map.mp ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact ⟨i,⟨t,orig,hi⟩,rfl⟩
  have proof : LocalCover gs (On xs) (On ys) := by
    refine ⟨apart,?_,?_,?_,?_⟩
    · intro w
      exact (original w).1.relabel f (fun p hp q hq => inj _ (inside w p hp) _ (inside w q hq))
    · intro w p hp
      obtain ⟨i,hi,rfl⟩ := back w p hp
      exact (allowed _ (inside w i hi)).2.1
    · intro u v p hp hq
      obtain ⟨i,hi,e⟩ := back u p hp
      obtain ⟨j,hj,d⟩ := back v p hq
      have eq := inj _ (inside u i hi) _ (inside v j hj) (e.trans d.symm)
      subst j
      exact Subtype.ext (dis _ u.property _ v.property _ ((original u).2 _ hi) ((original v).2 _ hj))
    · intro l hl
      obtain ⟨k,idx⟩ := indexed l hl
      have hit : (blocked ys ||| matched (expanded up ws)).testBit k = true := by
        rw [coverage, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true idx.1
      rw [Nat.testBit_or,Bool.or_eq_true] at hit
      rcases hit with h | h
      · exact .inl (blocked_hit idx h)
      obtain ⟨t,ht,sub⟩ := match_hit idx h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
      obtain ⟨w,hw,hw'⟩ := List.mem_flatMap.mp hr
      refine .inr ⟨⟨w,hw⟩, r.map f, List.mem_map.mpr ⟨_,hw',rfl⟩, ?_⟩
      intro p hp
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      apply sub
      apply List.mem_append.mpr
      rcases (allowed _ (inside ⟨w,hw⟩ i ⟨_,hw',hi⟩)).2.2 with e | e
      · exact .inl (e.symm ▸ hi)
      · exact .inr (List.mem_map.mpr ⟨_,hi,e.symm⟩)
  exact proof.safe

def test (xs ys : List Cell) (z : Cell) (ws : List Nat)
    (up : Cell → Cell) (ts : List Tree) (fixed : List Cell) : Bool :=
  let support := ws.flatMap (Packed.slots catalog)
  checkTrees up ts && unique support &&
    (support.all fun i => (lineMask (FamilyLate.slots ts ++ fixed)).testBit i.val) &&
    !((lineMask ys).testBit z.val) &&
    (lineMask (reserve ts) &&& lineMask fixed == 0) &&
    (lineMask (reserve ts ++ fixed) &&& lineMask xs == 0) &&
    (lineMask (reserve ts ++ fixed ++ xs) &&& lineMask (z :: ys) == 0) &&
    (blocked (z :: ys) ||| matched (expanded up ws) == 2^109 - 1)

private theorem room_mem {p : Cell} (h : p ∈ (branches ts).flatten) : p ∈ reserve ts := by
  simpa [reserve, branches, List.flatMap_def] using h

theorem leaf (xs ys : List Cell) (z : Cell) (ws : List Nat)
    (up : Cell → Cell) (ts : List Tree) (fixed : List Cell)
    (accepted : test xs ys z ws up ts fixed = true) : Receives xs ys (branches ts) := by
  simp only [test,checkTrees,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,lineMask_spec] at accepted
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨uniqueT,walk⟩,uniqueP⟩,inside⟩,fresh⟩,dis⟩,apart⟩,clear⟩,done⟩ := accepted
  have forest := forest_of_chain (unique_sound uniqueT) walk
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

  have sep (i : Cell) (hi : i ∈ a) (h : i ∈ z :: ys) :=
    separate clear i ((lineMask_spec _ _).mpr (subset i hi)) ((lineMask_spec _ _).mpr h)
  refine ⟨z, fun h => sep _ h List.mem_cons_self,
    fun h => by simp [(lineMask_spec z ys).mpr h] at fresh, ?_⟩
  exact adapt (unique_sound uniqueP) inside (move.join base split) sep done

end Cube5.SPush.Flex

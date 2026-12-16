import Cube5.NetworkWiring
import Cube5.SPushCore

namespace Cube5.Network
open Packed FamilyLate
variable {g : Wiring} {xs ys : List Cell}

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

def expanded (g : Wiring) (ws : List Nat) : Targets :=
  (ws.flatMap (placed catalog)).map fun t => t ++ (t.map g.first ++ t.map g.second)

private theorem adapt {ws : List Nat} {domain room : List Cell}
    (ok : (ws.flatMap (Packed.slots catalog)).Nodup)
    (included : ∀ p ∈ ws.flatMap (Packed.slots catalog), p ∈ domain)
    (flex : Network.Fits g domain room (On xs))
    (apart : ∀ p ∈ xs, p ∉ ys)
    (coverage : blocked ys ||| matched (expanded g ws) = 2^109 - 1) :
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
      exact (allowed _ (inside w i hi)).2.2
    · intro u v p hp hq
      obtain ⟨i,hi,e⟩ := back u p hp
      obtain ⟨j,hj,d⟩ := back v p hq
      have eq := inj _ (inside u i hi) _ (inside v j hj) (e.trans d.symm)
      subst j
      exact Subtype.ext (dis _ u.property _ v.property _ ((original u).2 _ hi) ((original v).2 _ hj))
    · intro l hl
      obtain ⟨k,idx⟩ := indexed l hl
      have hit : (blocked ys ||| matched (expanded g ws)).testBit k = true := by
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
      rcases (allowed _ (inside ⟨w,hw⟩ i ⟨_,hw',hi⟩)).2.1 with e | e | e
      · exact .inl (e.symm ▸ hi)
      · exact .inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,hi,e.symm⟩)))
      · exact .inr (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,hi,e.symm⟩)))
  exact proof.safe


def check (xs ys : List Cell) (z : Cell) (ws : List Nat) (g : Wiring)
    (roots : List Cell) : Bool :=
  let support := ws.flatMap (Packed.slots catalog)
  let pool := support ++ roots
  unique pool && support.all (rule g pool) &&
    !((lineMask ys).testBit z.val) &&
    (lineMask pool &&& lineMask xs == 0) &&
    (lineMask (pool ++ xs) &&& lineMask (z :: ys) == 0) &&
    (blocked (z :: ys) ||| matched (expanded g ws) == 2^109 - 1)

def Responds (xs ys : List Cell) (g : Wiring) (roots : List Cell) (ws : List Nat) :=
  ∀ ds, ds ⊆ (ws.flatMap (Packed.slots catalog) ++ roots) →
    Independent g ds → Delay.Answer (On (ds ++ xs)) (On ys)

/-- All independent sets of deleted cells are certified by a single
    wiring. A slot may have two replacements chosen on different lines
    of play, subject to a joint matching over the entire board. -/
theorem defend (xs ys : List Cell) (z : Cell) (ws : List Nat) (g : Wiring)
    (roots : List Cell) (ok : check xs ys z ws g roots = true) :
    Responds xs ys g roots ws := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,lineMask_spec] at ok
  obtain ⟨⟨⟨⟨⟨uniq,linked⟩,fresh⟩,avoid⟩,clear⟩,done⟩ := ok
  let support := ws.flatMap (Packed.slots catalog)
  let pool := support ++ roots
  have nd : pool.Nodup := unique_sound uniq
  have inc : support ⊆ pool := fun _ m => List.mem_append_left _ m
  have distinctSlots : support.Nodup := (List.pairwise_append.mp nd).1
  intro ds sub free
  have apart (i : Cell) (m : i ∈ pool) : i ∉ xs := fun h =>
    separate avoid i ((lineMask_spec _ _).mpr m) ((lineMask_spec _ _).mpr h)
  have move := assigned linked inc distinctSlots nd apart free
  have sep (i : Cell) (hi : i ∈ ds ++ xs) (h : i ∈ z :: ys) : False :=
    separate clear i ((lineMask_spec _ _).mpr (List.mem_append.mpr
      ((List.mem_append.mp hi).imp_left fun mem => sub mem))) ((lineMask_spec _ _).mpr h)
  refine intervention z ⟨fun h => sep _ h List.mem_cons_self,
    fun h => by simp [(lineMask_spec z ys).mpr h] at fresh⟩ ?_
  exact adapt distinctSlots (fun _ m => m) move sep done

end Cube5.Network

#print axioms Cube5.Network.defend

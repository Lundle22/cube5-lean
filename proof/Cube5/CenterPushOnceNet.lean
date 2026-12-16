import Cube5.CenterPushOnce
import Cube5.NetStampFast
import Cube5.NetStampRows

namespace Cube5.Once
open Packed FamilyLate Network NetStamp
variable {g : Wiring} {xs ys : List Cell}

private theorem standing {x o : Marks} {ι : Type} {games : ι → Targets}
    (h : LocalCover games x o) : Threat.Standing x o := by
  refine ⟨fun a b => ∃ gs : ι → Targets, LocalCover gs a b,⟨games,h⟩,?_⟩
  rintro a b ⟨gs,d⟩
  refine ⟨d.noWin,?_⟩
  intro p fp
  refine ⟨d.noWinAfter fp,?_⟩
  by_cases room : ∃ q, Free (Put a p) b q
  · obtain ⟨q,fq,next⟩ := d.respond fp room
    exact .inr ⟨q,fq,next⟩
  exact .inl (fun q fq => room ⟨q,fq⟩)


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


private theorem adapt {ws : List Nat} {domain room : List Cell}
    (ok : (ws.flatMap (Packed.slots catalog)).Nodup)
    (included : ∀ p ∈ ws.flatMap (Packed.slots catalog), p ∈ domain)
    (flex : Network.Fits g domain room (On xs))
    (apart : ∀ p ∈ xs, p ∉ ys)
    (coverage : blocked ys ||| matched (expanded g ws) = 2^109 - 1) :
    Threat.Standing (On xs) (On ys) := by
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
  exact standing proof



def Holds (xs ys : List Cell) (z : Cell) (g : Wiring) (roots : List Cell) (ws : List Nat) :=
  ∀ ds, ds ⊆ (ws.flatMap (Packed.slots catalog) ++ roots) →
    Independent g ds → Free (On (ds ++ xs)) (On ys) z ∧
      Threat.Standing (On (ds ++ xs)) (On (z :: ys))

theorem fixedDefense (xs ys : List Cell) (z : Cell) (ws : List Nat) (g : Wiring)
    (roots : List Cell) (ok : check xs ys z ws g roots = true) :
    Holds xs ys z g roots ws := by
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
  refine ⟨⟨fun h => sep _ h List.mem_cons_self,
    fun h => by simp [(lineMask_spec z ys).mpr h] at fresh⟩,?_⟩
  exact adapt distinctSlots (fun _ m => m) move sep done


theorem fixedVerify (xs ys : List Cell) (z : Cell) (cs : List Stamp) (g : Wiring)
    (roots : List Cell) (s e r : Nat)
    (ok : validate xs ys z cs g roots s e r = true) :
    Holds xs ys z g roots (payload cs) := by
  simp only [validate,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨u,apart⟩,fresh⟩,avoid⟩,free⟩,covered⟩,ready⟩,checked⟩ := ok
  have q (p : Cell) (h : Bit s p) := walk_at checked p.isLt h
  have reaches (p : Cell) (h : Bit s p) : Guard g r p := by
    have x := q p h
    unfold quick at x
    dsimp only at x
    split at x
    · rename_i eq
      have a := eq_of_beq eq
      have b := eq_of_beq (Bool.and_eq_true_iff.mp x).1
      intro k t _
      rwa [← a,b,and_self]
    · rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at x
      intro k _ hit
      have nz : byte r p ≠ 0 := by
        intro eq
        have half := x.1.1.2
        simp [eq] at half
      rw [hit.resolve_left nz]
      exact ⟨x.1.2,x.2⟩
  obtain ⟨nd,mask,placed⟩ := test_ok ready reaches
  have conc : lineMask (cells cs ++ roots) = s ||| lineMask roots := by rw [or_mask,mask]
  apply fixedDefense xs ys z (payload cs) g roots
  have shape : List.flatMap (Packed.slots catalog) (payload cs) = cells cs := rfl
  simp only [Network.check,shape,Bool.and_eq_true,beq_iff_eq]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,fresh⟩,by rwa [conc]⟩,by rwa [or_mask,conc]⟩,by rwa [placed]⟩
  · apply unique_of
    refine List.pairwise_append.mpr ⟨nd,unique_sound u,?_⟩
    intro i hi j hj eq
    subst j
    exact separate apart i (by rw [← mask]; exact (lineMask_spec i _).mpr hi)
      ((lineMask_spec i _).mpr hj)
  · apply List.all_eq_true.mpr
    intro p hp
    have check := q p (by rw [← mask]; exact (lineMask_spec p _).mpr hp)
    rw [← conc] at check
    exact (quick_ok check).1


theorem fixedSubmit (xs ys : List Cell) (z : Cell) (cs : List Stamp) (a b l w n : Nat)
    (roots : List Cell) (s e r : Nat)
    (ok : faster xs ys z cs a b l w n roots s e r = true) :
    Holds xs ys z (wires a b l w n) roots (payload cs) := by
  apply fixedVerify xs ys z cs (wires a b l w n) roots s e r
  simp only [faster,fastTest_eq,Bool.and_eq_true] at ok
  rw [validate]
  rw [Bool.and_eq_true]
  exact ⟨by simpa only [Bool.and_eq_true] using ok.1,walkP_ok (by decide) ok.2⟩


/-- A nonempty column for each Boolean word supplies the witnesses for the wiring. -/
def columns (f : Cell → Nat) : List Cell → Nat → Bool
  | [], m => !(Nat.beq m 0)
  | p :: ps, m =>
    let yes := Nat.land m (f p)
    columns f ps yes && columns f ps (Nat.xor m yes)

private theorem available {f : Cell → Nat} {ds : List Cell} {m : Nat}
    (ok : columns f ds m = true) (w : Word) :
    ∃ i, m.testBit i = true ∧ ∀ p ∈ ds, (f p).testBit i = w p := by
  induction ds generalizing m with
  | nil =>
    by_cases pos : ∃ i, m.testBit i = true
    · exact ⟨pos.choose,pos.choose_spec,by simp⟩
    have zero : m = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have no := Bool.eq_false_iff.mpr (fun e : m.testBit i = true => pos ⟨i,e⟩)
      simp [no]
    simp [columns,zero] at ok
  | cons p ps ih =>
    rw [columns] at ok
    rw [Bool.and_eq_true] at ok
    cases want : w p with
    | true =>
      obtain ⟨i,h,v⟩ := ih ok.1
      change (m &&& f p).testBit i = true at h
      rw [Nat.testBit_and,Bool.and_eq_true] at h
      exact ⟨i,h.1,List.forall_mem_cons.mpr ⟨h.2.trans want.symm,v⟩⟩
    | false =>
      obtain ⟨i,h,v⟩ := ih ok.2
      change (m ^^^ (m &&& f p)).testBit i = true at h
      rw [Nat.testBit_xor,Nat.testBit_and] at h
      have both : m.testBit i = true ∧ (f p).testBit i = false := by
        cases ma : m.testBit i <;> cases va : (f p).testBit i <;> simp_all
      exact ⟨i,both.1,List.forall_mem_cons.mpr ⟨both.2.trans want.symm,v⟩⟩


def accepts (f : Cell → Nat) (s w : Nat) (ds : List Cell) : Bool :=
  ds.all (fun p => bit s p.val) && columns f ds (Nat.sub (Nat.shiftLeft 1 w) 1)

def Valid (z : Cell) (f : Cell → Nat) (s w : Nat) : Prop :=
  ∀ ds, accepts f s w ds = true →
    Free (On (ds ++ [18,62])) (On [12,0,24,33,91,104]) z ∧
    Threat.Standing (On (ds ++ [18,62])) (On [z,12,0,24,33,91,104])

theorem certify (z : Cell) (cs : List Stamp) (a b l w n : Nat)
    (roots : List Cell) (s e r t : Nat)
    (ok : faster [18,62] [12,0,24,33,91,104] z cs a b l w n roots s e r = true ∧
      (Rows.stampMask cs ||| lineMask roots) = t) :
    Valid z (wires a b l w n).bits t w := by
  intro ds test
  have result := fixedSubmit [18,62] [12,0,24,33,91,104] z cs a b l w n roots s e r ok.1
  apply result ds
  · intro p hp
    have member := List.all_eq_true.mp (Bool.and_eq_true_iff.mp test).1 p hp
    rw [bitEq,← ok.2,Rows.stampMask_eq,← or_mask,lineMask_spec] at member
    exact member
  · intro wanted
    obtain ⟨i,_,agree⟩ := available (Bool.and_eq_true_iff.mp test).2 wanted
    exact ⟨i,agree⟩

end Cube5.Once

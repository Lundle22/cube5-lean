import Cube5.SPushCutPlan
import Cube5.SPushCutMoves

noncomputable section

namespace Cube5.SPushCut

open QuadMask Packed Delay Outside

def Guard (m : Nat) := ∀ xs, Hard xs → ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y →
    m.testBit (atPair x y) = true

def Removes (m n : Nat) := Guard m → Guard n

def initial := grid (freeCells.map fun x => [x])

private theorem insideStart {x y : Cell} (hx : x ∈ freeCells) (hy : y ∈ freeCells)
        (ne : x ≠ y) : initial.testBit (atPair x y) = true := by
    let bs := freeCells.map fun x => [x]
    have a : (raster (lineMask bs.flatten) bs.flatten).testBit (atPair x y) = true :=
        (raster_spec _ _ _ _).mpr ⟨List.mem_flatten.mpr ⟨[x],List.mem_map_of_mem hx,List.mem_cons_self⟩,
          List.mem_flatten.mpr ⟨[y],List.mem_map_of_mem hy,List.mem_cons_self⟩⟩
    have b : (clashes bs).testBit (atPair x y) = false := by
        suffices h : ∀ zs : List Cell, (clashes (zs.map fun p => [p])).testBit (atPair x y) = false from h _
        intro zs
        induction zs with
        | nil => simp [clashes]
        | cons v vs ih =>
          rw [List.map_cons,clashes,Nat.testBit_or,ih]
          by_cases yes : (raster (lineMask [v]) [v]).testBit (atPair x y) = true
          · obtain ⟨a,b⟩ := (raster_spec [v] [v] _ _).mp yes
            exact False.elim (ne ((List.mem_singleton.mp a).trans (List.mem_singleton.mp b).symm))
          · simp [yes]
    unfold initial grid
    rw [Nat.testBit_xor,Nat.testBit_and]
    change (_ ^^ (_ && (clashes bs).testBit (atPair x y))) = true
    rw [a,b]
    rfl

theorem start : Guard initial := by
    intro xs h x hx y hy ne
    exact insideStart (h.2.2.1 hx) (h.2.2.1 hy) ne

theorem compose {m n k : Nat} (a : Removes m n) (b : Removes n k) : Removes m k :=
    fun h => b (a h)

def singleton (x y : Cell) : Nat := raster (lineMask [y]) [x]

def images (x y : Cell) : List Move → Nat
    | [] => 0
    | t :: ts => singleton (t.f x) (t.f y) ||| singleton (t.f y) (t.f x) ||| images x y ts

def suppress (m : Nat) (x y : Cell) : Nat :=
    m ^^^ (m &&& images x y transforms)

private theorem image {x y p q : Cell} {ts : List Move}
        (h : (images x y ts).testBit (atPair p q) = true) :
        ∃ t : Move, (p = t.f x ∧ q = t.f y) ∨ (p = t.f y ∧ q = t.f x) := by
    induction ts with
    | nil => simp [images] at h
    | cons t ts ih =>
      simp only [images, singleton, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with (a|b)|c
      · exact ⟨t,.inl (by simpa using (raster_spec _ _ _ _).mp a)⟩
      · exact ⟨t,.inr (by simpa using (raster_spec _ _ _ _).mp b)⟩
      exact ih c

private theorem excludes {m : Nat} {x y : Cell} (bound : Guard m)
        (done : OpenPair x y (slice m x y)) {xs : List Cell} (hard : Hard xs)
        (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) : False := by
    have edge := bound xs hard
    obtain ⟨len,nd,_,nowin,no⟩ := hard
    have hy' : y ∈ xs.erase x := (List.mem_erase_of_ne ne.symm).mpr hy
    have size : ((xs.erase x).erase y).length = 2 := by
        rw [List.length_erase_of_mem hy',List.length_erase_of_mem hx,len]
    obtain ⟨r,u,rest⟩ : ∃ r u, (xs.erase x).erase y = [r,u] := by
        generalize ((xs.erase x).erase y) = zs at *
        match zs with
        | [r,u] => exact ⟨r,u,rfl⟩
        | [] | [_] | _ :: _ :: _ :: _ => simp at size
    have nd' := nd.erase x
    have rest_nd := nd'.erase y
    rw [rest,List.nodup_cons] at rest_nd
    have ru : r ≠ u := by simpa using rest_nd.1
    have inside (z : Cell) : z ∈ [r,u] ↔ z ≠ y ∧ z ≠ x ∧ z ∈ xs := by
        rw [← rest,nd'.mem_erase_iff,nd.mem_erase_iff]
    obtain ⟨ry,rx,hr⟩ := (inside r).mp (by simp)
    obtain ⟨uy,ux,hu⟩ := (inside u).mp (by simp)
    have same : marks [u,r,y,x] = marks xs := by
        funext i
        have every : i ∈ xs ↔ i = u ∨ i = r ∨ i = y ∨ i = x := by
            refine ⟨?_,?_⟩
            · intro h
              by_cases iy : i = y
              · simp [iy]
              by_cases ix : i = x
              · simp [ix]
              have mem := (inside i).mpr ⟨iy,ix,h⟩
              rcases List.mem_cons.mp mem with e | e
              · exact .inr (.inl e)
              exact .inl (List.mem_singleton.mp e)
            · rintro (rfl|rfl|rfl|rfl) <;> assumption
        simp [marks,On,every,or_assoc]
    apply no
    rw [← same]
    apply done r u
    · exact slice_iff.mpr ⟨edge _ hx _ hy ne,edge _ hr _ hu ru,edge _ hr _ hx rx,
          edge _ hx _ hu ux.symm,edge _ hr _ hy ry,edge _ hy _ hu uy.symm⟩
    rwa [same]

theorem erase {m : Nat} {x y : Cell} (done : OpenPair x y (slice m x y)) :
        Removes m (suppress m x y) := by
    intro bound xs h p hp q hq ne
    have ok := bound xs h p hp q hq ne
    have avoid : (images x y transforms).testBit (atPair p q) ≠ true := by
        intro found
        obtain ⟨t,side⟩ := image found
        have lead (i : Cell) (mem : t.f i ∈ xs) : i ∈ xs.map t.g := by
            simpa only [t.iso.left] using (List.mem_map_of_mem (f := t.g) mem)
        apply excludes bound done (t.inv.hard h)
        · apply lead
          rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
        · apply lead
          rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
        · intro e
          apply ne
          rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [e]
    simp [suppress,Nat.testBit_xor,Nat.testBit_and,ok,avoid]

theorem shrink {x y : Cell} {m n a b : Nat} (done : OpenPair x y a) (extra : OpenPair x y b)
        (included : slice m x y &&& (a ||| b) = slice m x y)
        (cut : suppress m x y = n) : Removes m n := by
    rw [← cut]
    apply erase (x := x) (y := y)
    intro r u hit
    apply merge done extra r u
    have eq := congrArg (fun z => z.testBit (atPair r u)) included
    simpa [Nat.testBit_and,hit] using eq

theorem single (all : Removes initial 0) : Defenses.SingleRest := by
    intro xs sample _ _ p free _
    obtain ⟨size,nd,sub,apart,quiet⟩ := sample.1
    have has : (93 : Cell) ∈ xs := sub List.mem_cons_self
    let ds := p :: xs.erase 93
    have eq : marks ds = On (p :: xs) := by
        funext i
        by_cases h : i = 93
        · simp [marks,On,ds,h,has]
        simp [marks,On,ds,h,List.mem_erase_of_ne h]
    apply Classical.byContradiction
    intro wrong
    have h : Hard ds := by
        refine ⟨?_,?_,?_,?_,by rwa [eq]⟩
        · simp [ds,List.length_erase_of_mem has,size]
        · exact List.nodup_cons.mpr ⟨fun m => free.1 (List.mem_of_mem_erase m),nd.erase _⟩
        · intro i hi
          apply (free_iff i).mpr
          rcases List.mem_cons.mp hi with rfl | h
          · exact ⟨fun e => free.1 (e.symm ▸ has),free.2⟩
          obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp h
          exact ⟨ne,apart _ mem⟩
        rw [eq,← put_on]
        exact quiet p free
    have rest : (xs.erase 93).length = 3 := by rw [List.length_erase_of_mem has,size];rfl
    have existsNext : ∃ i, i ∈ xs.erase 93 := by
        cases e : xs.erase 93 with
        | nil => simp [e] at rest
        | cons i is => exact ⟨i,List.mem_cons_self⟩
    obtain ⟨i,hi⟩ := existsNext
    have edge := all start ds h p List.mem_cons_self i (List.mem_cons_of_mem _ hi)
        (fun e => free.1 (e.symm ▸ List.mem_of_mem_erase hi))
    simp at edge

end Cube5.SPushCut

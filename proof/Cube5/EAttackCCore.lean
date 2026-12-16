import Cube5.EAttackBCore
import Cube5.TriBook

namespace Cube5.EAttack.C
open CenterTriangle.Sharp CenterTriangle.Sharp.Seat Delay Packed

def Rest : Prop :=
  ∀ xs : List Cell, xs.length = 3 → (xs ++ base).Nodup →
    (∀ i ∈ xs ++ base, i ∉ 41 :: before) → cover 41 xs →
    Quiet (On (xs ++ base)) (On (41 :: before)) →
    112 ∉ xs → Answer (On (xs ++ base)) (On (41 :: before))

abbrev danger1 : List Cell := [12,37,87]
abbrev danger2 : List Cell := [108,116,120]
abbrev forbidden : List Cell := [112,31,62,104,124,41,24,91,33,0]
def pool : List Cell := (List.finRange 125).filter (fun x => x ∉ forbidden)
def calmPool : List Cell := pool.filter (fun x => decide (x ∉ danger1 ∧ x ∉ danger2))
def side1 : List Cell := pool.filter (fun x => x ∉ danger1)
def side2 : List Cell := pool.filter (fun x => x ∉ danger2)
def Ordinary : Prop := TriGrid.Middle (112 :: base) (41 :: before)
  (raster (lineMask pool) calmPool ||| raster (lineMask side1) danger1 |||
    raster (lineMask side2) danger2)

private theorem danger1_gap : ∀ p ∈ danger1, ∀ q ∈ danger1, q ≠ p →
    ¬ Quiet (On (q :: p :: 112 :: base)) (On (41 :: before)) := by
  have line : ([12,37,62,87,112] : List Cell) ∈ lines := by decide +kernel
  have data : ∀ p ∈ danger1, ∀ q ∈ danger1, q ≠ p →
      ∃ r ∈ danger1, r ∉ q :: p :: 112 :: base ∧ r ∉ 41 :: before ∧
        [12,37,62,87,112] ⊆ r :: q :: p :: 112 :: base := by decide +kernel
  intro p hp q hq ne calm
  obtain ⟨r,_,x,y,inc⟩ := data p hp q hq ne
  apply calm r ⟨x,y⟩
  rw [put_on]
  exact ⟨_,line,fun i hi => inc hi⟩

private theorem danger2_gap : ∀ p ∈ danger2, ∀ q ∈ danger2, q ≠ p →
    ¬ Quiet (On (q :: p :: 112 :: base)) (On (41 :: before)) := by
  have line : ([104,108,112,116,120] : List Cell) ∈ lines := by decide +kernel
  have data : ∀ p ∈ danger2, ∀ q ∈ danger2, q ≠ p →
      ∃ r ∈ danger2, r ∉ q :: p :: 112 :: base ∧ r ∉ 41 :: before ∧
        [104,108,112,116,120] ⊆ r :: q :: p :: 112 :: base := by decide +kernel
  intro p hp q hq ne calm
  obtain ⟨r,_,x,y,inc⟩ := data p hp q hq ne
  apply calm r ⟨x,y⟩
  rw [put_on]
  exact ⟨_,line,fun i hi => inc hi⟩

private theorem answer41 (book : Ordinary)
    {xs : List Cell} (len : xs.length = 3) (nd : (xs ++ base).Nodup)
    (apart : ∀ i ∈ xs ++ base, i ∉ 41 :: before) (has : (112 : Cell) ∈ xs)
    (calm : Quiet (On (xs ++ base)) (On (41 :: before))) (avoid : (124 : Cell) ∉ xs) :
    Answer (On (xs ++ base)) (On (41 :: before)) := by
  obtain ⟨u,_,sep⟩ := List.pairwise_append.mp nd
  have unique : xs.Nodup := u
  have size : (xs.erase 112).length = 2 := by
    rw [List.length_erase_of_mem has,len]
  obtain ⟨q,p,eq⟩ : ∃ q p, xs.erase 112 = [q,p] := by
    cases h : xs.erase 112 with
    | nil => rw [h] at size; contradiction
    | cons q tail =>
      rw [h] at size
      cases tail with
      | nil => simp at size
      | cons p more =>
        simp only [List.length_cons] at size
        have short : more = [] := List.length_eq_zero_iff.mp (by omega)
        exact ⟨q,p,by rw [short]⟩
  have inside {i : Cell} (m : i ∈ [q,p]) : i ∈ pool := by
    rw [← eq] at m
    obtain ⟨no112,old⟩ := unique.mem_erase_iff.mp m
    have no124 : i ≠ 124 := fun e => avoid (e ▸ old)
    have free := apart i (List.mem_append_left base old)
    have noBase : i ∉ base := fun e => sep i old i e rfl
    have allowed : i ∉ forbidden := by
      change i ∉ 112 :: (base ++ 124 :: 41 :: before)
      intro hin
      have rest := (List.mem_cons.mp hin).resolve_left no112
      exact free ((List.mem_cons.mp ((List.mem_append.mp rest).resolve_left noBase)).resolve_left no124)
    have all : ∀ j : Cell, j ∈ List.finRange 125 := by decide +kernel
    exact List.mem_filter.mpr ⟨all i,decide_eq_true allowed⟩
  have hp := inside (i := p) (by simp)
  have hq := inside (i := q) (by simp)
  have diff : q ≠ p := by
    have d := unique.erase 112
    rw [eq] at d
    exact fun e => (List.nodup_cons.mp d).1 (List.mem_singleton.mpr e)
  have align : On (xs ++ base) = On (q :: p :: 112 :: base) := by
    have perm := List.perm_cons_erase has
    rw [eq] at perm
    funext i
    apply propext
    simp only [On,List.mem_append,perm.mem_iff,List.mem_cons,List.not_mem_nil]
    simp [or_comm,or_left_comm,or_assoc]
  rw [align] at calm ⊢
  have ok : (raster (lineMask pool) calmPool ||| raster (lineMask side1) danger1 |||
      raster (lineMask side2) danger2).testBit (128*p.val+q.val) = true := by
    simp only [Nat.testBit_or,Bool.or_eq_true,raster_spec]
    by_cases a : p ∈ danger1
    · exact .inl (.inr ⟨a,List.mem_filter.mpr ⟨hq,decide_eq_true
        (fun b => danger1_gap p a q b diff calm)⟩⟩)
    by_cases c : p ∈ danger2
    · exact .inr ⟨c,List.mem_filter.mpr ⟨hq,decide_eq_true
        (fun b => danger2_gap p c q b diff calm)⟩⟩
    exact .inl (.inl ⟨List.mem_filter.mpr ⟨hp,decide_eq_true ⟨a,c⟩⟩,hq⟩)
  obtain ⟨z,xFree,oFree,next⟩ := book p q diff ok
  exact .inr ⟨z,⟨xFree,oFree⟩,by rw [put_on]; exact next⟩

theorem bridge (book : Ordinary) (rest : Rest) : EAttack.B.Rest := by
  intro xs len nd apart inc calm both
  by_cases hit : (112 : Cell) ∈ xs
  · exact answer41 book len nd apart hit calm (both hit)
  exact rest xs len nd apart inc calm hit

end Cube5.EAttack.C

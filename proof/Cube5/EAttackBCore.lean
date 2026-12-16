import Cube5.EAttackRestCore
import Cube5.TriBook

namespace Cube5.EAttack.B
open CenterTriangle.Sharp CenterTriangle.Sharp.Seat Delay Packed

def Rest : Prop :=
  ∀ xs : List Cell, xs.length = 3 → (xs ++ base).Nodup →
    (∀ i ∈ xs ++ base, i ∉ 41 :: before) → cover 41 xs →
    Quiet (On (xs ++ base)) (On (41 :: before)) →
    (112 ∈ xs → 124 ∉ xs) → Answer (On (xs ++ base)) (On (41 :: before))

abbrev danger : List Cell := [26,36,46]
abbrev forbidden : List Cell := [41,31,62,104,112,83,24,91,33,0]
def pool : List Cell := (List.finRange 125).filter (fun x => x ∉ forbidden)
def calmPool : List Cell := pool.filter (fun x => x ∉ danger)
def Ordinary : Prop := TriGrid.Middle (41 :: base) (83 :: before)
  (raster (lineMask pool) calmPool ||| raster (lineMask calmPool) pool)

private theorem danger_gap : ∀ p ∈ danger, ∀ q ∈ danger, q ≠ p →
    ¬ Quiet (On (q :: p :: 41 :: base)) (On (83 :: before)) := by
  have line : ([26,31,36,41,46] : List Cell) ∈ lines := by decide +kernel
  have data : ∀ p ∈ danger, ∀ q ∈ danger, q ≠ p →
      ∃ r ∈ danger, r ∉ q :: p :: 41 :: base ∧ r ∉ 83 :: before ∧
        [26,31,36,41,46] ⊆ r :: q :: p :: 41 :: base := by decide +kernel
  intro p hp q hq ne calm
  obtain ⟨r,_,x,y,inc⟩ := data p hp q hq ne
  apply calm r ⟨x,y⟩
  rw [put_on]
  exact ⟨_,line,fun i hi => inc hi⟩

private theorem answer83 (book : Ordinary)
    {xs : List Cell} (len : xs.length = 3) (nd : (xs ++ base).Nodup)
    (apart : ∀ i ∈ xs ++ base, i ∉ 83 :: before) (has : (41 : Cell) ∈ xs)
    (calm : Quiet (On (xs ++ base)) (On (83 :: before))) (avoid : (112 : Cell) ∉ xs) :
    Answer (On (xs ++ base)) (On (83 :: before)) := by
  obtain ⟨u,_,sep⟩ := List.pairwise_append.mp nd
  have unique : xs.Nodup := u
  have size : (xs.erase 41).length = 2 := by
    rw [List.length_erase_of_mem has,len]
  obtain ⟨q,p,eq⟩ : ∃ q p, xs.erase 41 = [q,p] := by
    cases h : xs.erase 41 with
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
    obtain ⟨no41,old⟩ := unique.mem_erase_iff.mp m
    have no112 : i ≠ 112 := fun e => avoid (e ▸ old)
    have free := apart i (List.mem_append_left base old)
    have noBase : i ∉ base := fun e => sep i old i e rfl
    have allowed : i ∉ forbidden := by
      change i ∉ 41 :: (base ++ 112 :: 83 :: before)
      intro hin
      have rest := (List.mem_cons.mp hin).resolve_left no41
      exact free ((List.mem_cons.mp ((List.mem_append.mp rest).resolve_left noBase)).resolve_left no112)
    have all : ∀ j : Cell, j ∈ List.finRange 125 := by decide +kernel
    exact List.mem_filter.mpr ⟨all i,decide_eq_true allowed⟩
  have hp := inside (i := p) (by simp)
  have hq := inside (i := q) (by simp)
  have diff : q ≠ p := by
    have d := unique.erase 41
    rw [eq] at d
    exact fun e => (List.nodup_cons.mp d).1 (List.mem_singleton.mpr e)
  have align : On (xs ++ base) = On (q :: p :: 41 :: base) := by
    have perm := List.perm_cons_erase has
    rw [eq] at perm
    funext i
    apply propext
    simp only [On,List.mem_append,perm.mem_iff,List.mem_cons,List.not_mem_nil]
    simp [or_comm,or_left_comm,or_assoc]
  rw [align] at calm ⊢
  have ok : (raster (lineMask pool) calmPool ||| raster (lineMask calmPool) pool).testBit
      (128*p.val+q.val) = true := by
    rw [Nat.testBit_or,Bool.or_eq_true,raster_spec,raster_spec]
    by_cases a : p ∈ danger
    · exact .inr ⟨hp,List.mem_filter.mpr ⟨hq,decide_eq_true
        (fun b => danger_gap p a q b diff calm)⟩⟩
    exact .inl ⟨List.mem_filter.mpr ⟨hp,decide_eq_true a⟩,hq⟩
  obtain ⟨z,xFree,oFree,next⟩ := book p q diff ok
  exact .inr ⟨z,⟨xFree,oFree⟩,by rw [put_on]; exact next⟩

theorem bridge (book : Ordinary) (rest : Rest) : EAttack.Rest := by
  intro q m xs len nd apart inc calm no20 only83 both
  simp only [choices,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · exact rest xs len nd apart inc calm (both rfl)
  · exact answer83 book len nd apart (inc.2.1 (by decide)) calm (only83 rfl)
  exact False.elim (no20 rfl)

end Cube5.EAttack.B

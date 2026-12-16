import Cube5.SharpChecks

namespace Cube5.CenterTriangle.Sharp.Seat
open Delay

def QuietPlan : Prop :=
  ∀ q ∈ choices, ∀ xs : List Cell, xs.length = 3 → (xs ++ base).Nodup →
    (∀ i ∈ xs ++ base, i ∉ q :: before) → cover q xs →
    Quiet (On (xs ++ base)) (On (q :: before)) →
    Answer (On (xs ++ base)) (On (q :: before))

private theorem out {xs l : List Cell} (fill : ∀ i ∈ l, On (xs ++ base) i) :
    loose l ⊆ xs := by
  intro i hi
  obtain ⟨il,hb⟩ := List.mem_filter.mp hi
  exact (List.mem_append.mp (fill i il)).resolve_right (of_decide_eq_true hb)

theorem reply (ready : AllCases) (quiet : QuietPlan)
    {q : Cell} (ok : q ∈ choices) {xs : List Cell} (n : xs.length = 3)
    (nd : (xs ++ base).Nodup) (apart : ∀ i ∈ xs ++ base, i ∉ q :: before)
    (inc : cover q xs) (clear : ¬ Win (On (xs ++ base))) :
    Answer (On (xs ++ base)) (On (q :: before)) := by
  by_cases danger : ∃ h, Gap (On (xs ++ base)) (On (q :: before)) h
  · obtain ⟨h,free,l,hl,fill⟩ := danger
    have openLine (i : Cell) (m : i ∈ l) : i ∉ q :: before :=
      (fill i m).elim (fun e => e.symm ▸ free.2) (apart i)
    have inside : h ∈ l := by
      apply Classical.byContradiction
      intro miss
      exact clear ⟨l,hl,fun i hi => (fill i hi).resolve_left (fun e => miss (e ▸ hi))⟩
    have hh : h ∈ loose l := List.mem_filter.mpr ⟨inside,decide_eq_true (fun e =>
      free.1 (List.mem_append_right xs e))⟩
    have sub : remain l h ⊆ xs := by
      intro i hi
      obtain ⟨ne,mem⟩ := (show (loose l).Nodup from (line_cells _ hl).2.filter _).mem_erase_iff.mp hi
      obtain ⟨il,hb⟩ := List.mem_filter.mp mem
      exact (List.mem_append.mp ((fill i il).resolve_left ne)).resolve_right (of_decide_eq_true hb)
    have rd : (remain l h).Nodup := ((line_cells _ hl).2.filter _).erase _
    have eq : (remain l h).length = 3 := by
      have lower := fourFree _ ok _ hl openLine
      have upper := cover_length rd sub
      unfold remain at *
      rw [List.length_erase_of_mem hh] at upper ⊢
      omega
    have same := sameMarks rd (eq.trans n.symm) sub
    have take {i : Cell} (hi : i ∈ xs) : i ∈ remain l h := by
      change On (remain l h) i
      rwa [same]
    have valid : active q (remain l h) = true := by
      obtain ⟨⟨i,has,chosen⟩,a,b⟩ := inc
      exact Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨i,take has,decide_eq_true chosen⟩,
        decide_eq_true ⟨fun e => take (a e),fun e => take (b e)⟩⟩
    obtain ⟨e,m,test⟩ := List.any_eq_true.mp (classify _ ok _ hl _ inside openLine eq valid)
    obtain ⟨eq1,eq2,en,elen,part⟩ := of_decide_eq_true test
    have align : On (e.2.2 ++ base) = On (xs ++ base) := by
      have pre := sameMarks en (elen.trans n.symm) (fun i hi => sub (part i hi))
      funext i
      apply propext
      simp only [On,List.mem_append]
      exact or_congr (Iff.of_eq (congrFun pre i)) Iff.rfl
    have answer := ready e m
    unfold Case at answer
    rw [align,eq1,eq2] at answer
    exact .inr ⟨h,free,by rwa [put_on]⟩
  exact quiet _ ok xs n nd apart inc (fun h f w => danger ⟨h,f,w⟩)

private theorem fewer {us ys : List Cell} (n : Nat)
    (geometry : ∀ l ∈ lines, (∀ i ∈ l, i ∉ ys) → n ≤ (loose l).length)
    (bound : us.length < n) (apart : ∀ i ∈ us ++ base, i ∉ ys) :
    ¬ Win (On (us ++ base)) := by
  rintro ⟨l,hl,fill⟩
  have enough := geometry _ hl (fun i m => apart i (fill i m))
  have short := cover_length ((line_cells l hl).2.filter _) (out fill)
  exact Nat.not_le_of_lt bound (Nat.le_trans enough short)

private theorem play {x y q : Cell}
    (ready : AllCases) (quiet : QuietPlan)
    (ok : q ∈ choices) (ys : y ∈ starts)
    (nd : ([x,y] ++ base).Nodup) (apart : ∀ i ∈ [x,y] ++ base, i ∉ q :: before)
    (a : q ≠ 41 → 41 ∈ [x,y]) (b : q = 20 → 83 ∈ [x,y]) :
    Safe (On ([x,y] ++ base)) (On (q :: before)) := by
  have tiny : ([x,y] : List Cell).length < 4 := by simp
  apply Safe.of_step (fewer 4 (fourFree _ ok) tiny apart)
  right
  intro p free
  have sep (i : Cell) (m : i ∈ [p,x,y] ++ base) : i ∉ q :: before :=
    (List.mem_cons.mp m).elim (fun eq => eq.symm ▸ free.2) (apart i)
  have clear := fewer 4 (fourFree _ ok) (by simp : [p,x,y].length < 4) sep
  rw [put_on]
  refine ⟨clear,reply ready quiet ok (xs := [p,x,y]) rfl
    (List.nodup_cons.mpr ⟨free.1,nd⟩) sep ?_ clear⟩
  exact ⟨⟨y,by simp,ys⟩,fun m => List.mem_cons_of_mem p (a m),
    fun m => List.mem_cons_of_mem p (b m)⟩

private theorem choose {x y : Cell} :
    ∃ q ∈ choices, q ∉ [x,y] ∧ (q ≠ 41 → 41 ∈ [x,y]) ∧ (q = 20 → 83 ∈ [x,y]) := by
  by_cases a : 41 ∈ [x,y]
  · by_cases b : 83 ∈ [x,y]
    · refine ⟨20,by decide,?_,fun _ => a,fun _ => b⟩
      intro bad
      have three : ([20,41,83] : List Cell) ⊆ [x,y] :=
        List.cons_subset.mpr ⟨bad,List.cons_subset.mpr ⟨a,by simpa using b⟩⟩
      have n := cover_length (by decide : ([20,41,83] : List Cell).Nodup) three
      contradiction
    · exact ⟨83,by decide,b,fun _ => a,fun e => False.elim ((by decide : (83 : Cell) ≠ 20) e)⟩
  · exact ⟨41,by decide,a,fun n => False.elim (n rfl),fun e => False.elim ((by decide : (41 : Cell) ≠ 20) e)⟩

theorem anchor (ready : AllCases) (quiet : QuietPlan) : Anchor := by
  intro y ys
  have info : ∀ z ∈ starts, ([z] ++ base).Nodup ∧
      (∀ i ∈ [z] ++ base, i ∉ before) := by decide +kernel
  obtain ⟨nd,apart⟩ := info y ys
  have same : On [104,y,31,62] = On ([y] ++ base) := by
    funext i
    simp [On,base,or_left_comm,or_assoc,or_comm]
  rw [same]
  change Safe (On ([y] ++ base)) (Put (On [91,33,0]) 24)
  rw [put_on]
  refine Safe.of_step (on_short (by simp [base])) (.inr ?_)
  intro x free
  have sep (i : Cell) (m : i ∈ [x,y] ++ base) : i ∉ before :=
    (List.mem_cons.mp m).elim (fun eq => eq.symm ▸ free.2) (apart i)
  rw [put_on]
  obtain ⟨q,ok,miss,a,b⟩ := choose (x := x) (y := y)
  have allowed : ∀ u ∈ choices, u ∉ base ∧ u ∉ before := by decide
  have outside : q ∉ [x,y] ++ base := fun m =>
    (List.mem_append.mp m).elim miss (allowed _ ok).1
  refine ⟨fewer 3 threeFree (by simp : [x,y].length < 3) sep,
    .inr ⟨q,⟨outside,(allowed _ ok).2⟩,?_⟩⟩
  rw [put_on]
  refine play ready quiet ok ys (List.nodup_cons.mpr ⟨free.1,nd⟩) ?_ a b
  intro i hi m
  exact (List.mem_cons.mp m).elim (fun e => outside (e ▸ hi)) (sep i hi)

end Cube5.CenterTriangle.Sharp.Seat

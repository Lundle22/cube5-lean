import Cube5.Local

namespace Cube5

private theorem relabel_filter {f : Cell → Cell} {p : Cell} {t : List Cell}
    (faithful : ∀ j ∈ t, f j = f p → j = p) :
    (t.map f).filter (fun j => j ≠ f p) = (t.filter fun j => j ≠ p).map f := by
  induction t with
  | nil => rfl
  | cons i rest ih =>
    have tail := ih (fun j hj => faithful j (List.mem_cons_of_mem i hj))
    by_cases e : i = p
    · subst i; simp at tail ⊢; exact tail
    · have ne : f i ≠ f p := fun eq => e (faithful i List.mem_cons_self eq)
      simp [ne,e] at tail ⊢; exact tail

private theorem relabel_residual (f : Cell → Cell) (p q : Cell) {ts : Targets}
    (faithful : ∀ i, Uses ts i → ∀ j, j = p ∨ j = q → f i = f j → i = j) :
    Residual (ts.map fun t => t.map f) (f p) (f q) =
      (Residual ts p q).map fun t => t.map f := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    have tail := ih (by
      rintro i ⟨u,hu,hi⟩
      exact faithful i ⟨u,List.mem_cons_of_mem _ hu,hi⟩)
    have head := relabel_filter (f := f) (p := p) (t := t)
      (fun j hj => faithful j ⟨t, List.mem_cons_self,hj⟩ p (.inl rfl))
    have hit : f q ∈ t.map f ↔ q ∈ t := by
      refine ⟨?_,fun h => List.mem_map.mpr ⟨q,h,rfl⟩⟩
      intro h
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
      exact (faithful i ⟨t,List.mem_cons_self,hi⟩ q (.inr rfl) eq) ▸ hi
    unfold Residual at tail ⊢
    by_cases h : q ∈ t <;>
      simp only [List.map_cons, List.filter_cons, hit, h, not_true,
        decide_false, decide_true, Bool.false_eq_true, if_false, if_true, not_false_eq_true,
        List.map_cons, head, tail]

/-- Transport a local strategy by an injection on its support. No global
    symmetry or condition on any unused cell is needed. -/
theorem Guarded.relabel {ts : Targets} (guard : Guarded ts) (f : Cell → Cell)
    (inj : ∀ p, Uses ts p → ∀ q, Uses ts q → f p = f q → p = q) :
    Guarded (ts.map fun t => t.map f) := by
  let valid : Targets → Prop := fun us =>
    ∃ vs, Guarded vs ∧ (∀ i, Uses vs i → Uses ts i) ∧ us = vs.map fun t => t.map f
  refine ⟨⟨valid, ?_, ?_⟩, ts, guard, fun _ h => h, rfl⟩
  · rintro us ⟨vs, g, sub, rfl⟩ u hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    obtain ⟨i,hi,j,hj,ne⟩ := g.holes t ht
    exact ⟨f i, List.mem_map.mpr ⟨i,hi,rfl⟩, f j, List.mem_map.mpr ⟨j,hj,rfl⟩,
      fun eq => ne (inj i (sub i ⟨t,ht,hi⟩) j (sub j ⟨t,ht,hj⟩) eq)⟩
  · rintro us ⟨vs, g, sub, rfl⟩ p ⟨u,hu,hp⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have old : Uses vs i := ⟨t,ht,hi⟩
    obtain ⟨j,ne,used,after⟩ := g.reply old
    refine ⟨f j,fun eq => ne (inj j (sub j used) i (sub i old) eq),?_,
      Residual vs i j,after,?_,?_⟩
    · obtain ⟨v,hv,hj⟩ := used
      exact ⟨v.map f,List.mem_map.mpr ⟨v,hv,rfl⟩,List.mem_map.mpr ⟨j,hj,rfl⟩⟩
    · rintro k ⟨v,hv,hk⟩
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact sub k ⟨w,(List.mem_filter.mp hw).1,(List.mem_filter.mp hk).1⟩
    · apply relabel_residual
      rintro k hk l (rfl | rfl)
      · exact inj k (sub k hk) _ (sub _ old)
      · exact inj k (sub k hk) _ (sub _ used)

end Cube5

import Cube5.Game

namespace Cube5

/-- A list covering distinct cells must have room for all of them. -/
theorem cover_length {l xs : List Cell} (nd : l.Nodup) (cover : ∀ i ∈ l, i ∈ xs) :
    l.length ≤ xs.length := by
  induction l generalizing xs with
  | nil => simp
  | cons p tail ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have present := cover p List.mem_cons_self
    have smaller : ∀ i ∈ tail, i ∈ xs.erase p := by
      intro i hi
      have ne : i ≠ p := by rintro rfl; exact fresh hi
      exact (List.mem_erase_of_ne ne).mpr (cover i (List.mem_cons_of_mem p hi))
    have bound := ih rest smaller
    rw [List.length_erase_of_mem present] at bound
    have positive := List.length_pos_of_mem present
    rw [List.length_cons]
    omega

/-- Distinct lines require nine cells, even if they cross. -/
theorem two_lines_need_nine {l r xs : List Cell} (hl : l ∈ lines) (hr : r ∈ lines)
    (ne : l ≠ r) (left : ∀ i ∈ l, i ∈ xs) (right : ∀ i ∈ r, i ∈ xs) :
    9 ≤ xs.length := by
  obtain ⟨llen, lnd⟩ := line_cells l hl
  obtain ⟨rlen, rnd⟩ := line_cells r hr
  have meet : ∃ c : Cell, ∀ i ∈ l, i ∈ r → i = c := by
    by_cases common : ∃ c ∈ l, c ∈ r
    · obtain ⟨c, cl, cr⟩ := common
      exact ⟨c, fun _ il ir => lines_intersect_at_most_once hl hr ne il ir cl cr⟩
    · exact ⟨0, fun i il ir => False.elim (common ⟨i, il, ir⟩)⟩
  obtain ⟨c, only⟩ := meet
  have distinct : (l ++ r.erase c).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨lnd, rnd.erase c, ?_⟩
    intro i il j jr eq
    subst j
    obtain ⟨notC, ir⟩ := rnd.mem_erase_iff.mp jr
    exact notC (only i il ir)
  have bound : (l ++ r.erase c).length ≤ xs.length := by
    apply cover_length distinct
    intro i hi
    rcases List.mem_append.mp hi with il | ir
    · exact left i il
    · exact right i (List.mem_of_mem_erase ir)
  rw [List.length_append] at bound
  have rest : r.length - 1 ≤ (r.erase c).length := List.le_length_erase
  omega

private theorem completing_line {a : Marks} {p : Cell} (hp : ¬ a p)
    (wp : Win (Put a p)) (nw : ¬ Win a) :
    ∃ l ∈ lines, p ∈ l ∧ ∀ i ∈ l, a i ↔ i ≠ p := by
  obtain ⟨l, hl, fill⟩ := wp
  have marks (i : Cell) (hi : i ∈ l) : a i ↔ i ≠ p := by
    constructor
    · intro h eq
      exact hp (eq ▸ h)
    · exact fun ne => (fill i hi).resolve_left ne
  refine ⟨l, hl, ?_, marks⟩
  by_cases hit : p ∈ l
  · exact hit
  · exact False.elim (nw ⟨l, hl, fun i hi => (marks i hi).mpr (by rintro rfl; exact hit hi)⟩)

/-- With six or fewer marks, two potential winning moves must fill the same gap. -/
theorem gap_unique {a : Marks} {xs : List Cell} (sub : ∀ i, a i → i ∈ xs)
    (bound : xs.length ≤ 6) {p q : Cell} (hp : ¬ a p) (hq : ¬ a q)
    (wp : Win (Put a p)) (wq : Win (Put a q)) (nw : ¬ Win a) : p = q := by
  obtain ⟨l, hl, pl, left⟩ := completing_line hp wp nw
  obtain ⟨r, hr, _, right⟩ := completing_line hq wq nw
  by_cases same : l = r
  · subst r
    exact Decidable.byContradiction fun ne => hp ((right p pl).mpr ne)
  · have nine : 9 ≤ (p :: q :: xs).length := by
      apply two_lines_need_nine hl hr same
      · intro i hi
        by_cases eq : i = p
        · simp [eq]
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (sub i ((left i hi).mpr eq)))
      · intro i hi
        by_cases eq : i = q
        · simp [eq]
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (sub i ((right i hi).mpr eq)))
    simp only [List.length_cons] at nine
    omega

end Cube5

import Cube5.Game

namespace Cube5
open Classical

/-- Ignoring extra friendly marks is legal. If the virtual response was already
    ours, use any free cell and keep the inclusion for the next round. -/
theorem Survive.more_defense {n : Nat} {a b c : Marks}
    (h : Survive n a b) (more : ∀ x, b x → c x) : Survive n a c := by
  induction n generalizing a b c with
  | zero => exact h
  | succ n ih =>
    obtain ⟨clear, won | step⟩ := h
    · exact ⟨clear, Or.inl (win_mono more won)⟩
    refine ⟨clear, Or.inr ?_⟩
    intro p hp
    have virtual : Free a b p := ⟨hp.1, fun hb => hp.2 (more p hb)⟩
    obtain ⟨safeNow, future⟩ := step p virtual
    refine ⟨safeNow, ?_⟩
    by_cases available : ∃ q, Free (Put a p) c q
    · obtain ⟨r, hr⟩ := available
      rcases future with full | ⟨q, hq, cont⟩
      · exact (full r ⟨hr.1, fun hb => hr.2 (more r hb)⟩).elim
      by_cases occupied : c q
      · refine Or.inr ⟨r, hr, ih cont ?_⟩
        intro x hx
        rcases hx with same | old
        · exact Or.inr (same.symm ▸ occupied)
        · exact Or.inr (more x old)
      · refine Or.inr ⟨q, ⟨hq.1, occupied⟩, ih cont ?_⟩
        intro x hx
        exact Or.imp_right (more x) hx
    · exact Or.inl (fun q hq => available ⟨q, hq⟩)

theorem Safe.more_defense {a b c : Marks}
    (h : Safe a b) (more : ∀ x, b x → c x) : Safe a c :=
  fun n => (h n).more_defense more

theorem in_board (p : Cell) : p ∈ List.finRange 125 := by
  apply List.mem_iff_getElem.mpr
  refine ⟨p.val, by simp, ?_⟩
  rw [List.getElem_finRange]
  rfl

/-- At most one attack per free square. A finite winning strategy for the
    defender can be extended to every horizon without changing its moves. -/
theorem safe_of_cover {n : Nat} {a b : Marks} (xs : List Cell)
    (covers : ∀ p, Free a b p → p ∈ xs) (bound : xs.length ≤ n)
    (h : Survive n a b) : Safe a b := by
  induction n generalizing xs a b with
  | zero =>
    have empty : xs = [] := List.length_eq_zero_iff.mp (by omega)
    apply Safe.of_step h
    right
    intro p hp
    have member := covers p hp
    simp [empty] at member
  | succ n ih =>
    obtain ⟨clear, won | step⟩ := h
    · exact Safe.of_step clear (.inl won)
    apply Safe.of_step clear
    right
    intro p hp
    obtain ⟨safeNow, full | ⟨q, hq, cont⟩⟩ := step p hp
    · exact ⟨safeNow, .inl full⟩
    refine ⟨safeNow, .inr ⟨q, hq, ih (xs.erase p) ?_ ?_ cont⟩⟩
    · intro r hr
      have ne : r ≠ p := fun he => hr.1 (.inl he)
      exact (List.mem_erase_of_ne ne).mpr
        (covers r ⟨fun ar => hr.1 (.inr ar), fun br => hr.2 (.inr br)⟩)
    · rw [List.length_erase_of_mem (covers p hp)]
      omega

theorem safe_iff_125 {a b : Marks} : Safe a b ↔ Survive 125 a b :=
  ⟨fun h => h 125,
   safe_of_cover (List.finRange 125) (fun p _ => in_board p) (by simp)⟩

/-- In particular the same defender response must work for every future
    horizon, including after a change of the opponent's plan. -/
theorem Safe.step {a b : Marks} (h : Safe a b) (unfinished : ¬ Win b)
    {p : Cell} (free : Free a b p) :
    ¬ Win (Put a p) ∧ ((∀ q, ¬ Free (Put a p) b q) ∨
     ∃ q, Free (Put a p) b q ∧ Safe (Put a p) (Put b q)) := by
  have hs := h 126
  obtain ⟨clear, full | ⟨q, hq, cont⟩⟩ :=
    (hs.2.resolve_left unfinished) p free
  · exact ⟨clear, Or.inl full⟩
  · exact ⟨clear, Or.inr ⟨q, hq, safe_iff_125.mpr cont⟩⟩

/-- Positive attack tree. A win must survive every legal reply. The presence
    of at least one reply excludes counting a full-board draw as a win. -/
def Forces : Nat → Marks → Marks → Prop
  | 0, a, _ => Win a
  | n+1, a, b => Win a ∨ (¬ Win b ∧ ∃ p, Free a b p ∧
      (Win (Put a p) ∨ ((∃ q, Free (Put a p) b q) ∧
        ∀ q, Free (Put a p) b q → Forces n (Put a p) (Put b q))))

theorem not_survive_iff_forces {n : Nat} {a b : Marks} :
    ¬ Survive n a b ↔ Forces n a b := by
  induction n generalizing a b with
  | zero => simp [Survive, Forces]
  | succ n ih =>
    classical
    simp only [Survive, Forces, not_and_iff_not_or_not, not_or, not_not, not_forall,
      Classical.not_imp, not_exists, ih]
    have clause (A B : Prop) : (¬ A ∨ B) ↔ (A → B) := by
      by_cases h : A <;> simp [h]
    simp only [clause, exists_prop]

theorem safe_iff_no_force {a b : Marks} : Safe a b ↔ ¬ ∃ n, Forces n a b := by
  classical
  simp only [Safe, ← not_survive_iff_forces, not_exists, not_not]

end Cube5

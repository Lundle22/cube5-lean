import Cube5.Root
import Cube5.Threat

namespace Cube5

def Quiet (a b : Marks) := ∀ p, Free a b p → ¬ Win (Put a p)

theorem short_no_win {a : Marks} {xs : List Cell} (sub : ∀ i, a i → i ∈ xs)
    (size : xs.length < 5) : ¬ Win a := by
  rintro ⟨l, hl, belong⟩
  obtain ⟨len, nd⟩ := line_cells l hl
  have enough := cover_length nd (fun i hi => sub i (belong i hi))
  omega

theorem put_cover {a : Marks} {xs : List Cell} (sub : ∀ i, a i → i ∈ xs)
    (p : Cell) : ∀ i, Put a p i → i ∈ p :: xs :=
  fun i hi => List.mem_cons.mpr (Or.imp_right (sub i) hi)

theorem short_quiet {a b : Marks} {xs : List Cell} (sub : ∀ i, a i → i ∈ xs)
    (size : xs.length ≤ 3) : Quiet a b :=
  fun p _ => short_no_win (put_cover sub p) (by rw [List.length_cons]; omega)

/-- Reply to the unique immediate threat. If there is none, any free reply works. -/
theorem block_until_six {a b : Marks} {xs : List Cell} (sub : ∀ i, a i → i ∈ xs)
    (size : xs.length ≤ 6) (clear : ¬ Win a) (play : ∃ r, Free a b r) :
    ∃ q, Free a b q ∧ Quiet a (Put b q) := by
  by_cases danger : ∃ q, Free a b q ∧ Win (Put a q)
  · obtain ⟨q, hq, wq⟩ := danger
    refine ⟨q, hq, ?_⟩
    intro p hp wp
    exact hp.2 (.inl (gap_unique sub size hp.1 hq.1 wp wq clear))
  · obtain ⟨q, hq⟩ := play
    exact ⟨q, hq, fun p hp wp => danger ⟨p, ⟨hp.1, fun h => hp.2 (.inr h)⟩, wp⟩⟩

theorem survive_until_seven {a b : Marks} {xs : List Cell} {n : Nat}
    (sub : ∀ i, a i → i ∈ xs) (size : xs.length + n ≤ 7)
    (clear : ¬ Win a) (quiet : Quiet a b) : Survive n a b := by
  induction n generalizing a b xs with
  | zero => exact clear
  | succ n ih =>
    refine ⟨clear, Or.inr ?_⟩
    intro p hp
    have now := quiet p hp
    refine ⟨now, ?_⟩
    by_cases move : ∃ r, Free (Put a p) b r
    · right
      by_cases last : n = 0
      · subst n
        obtain ⟨q, hq⟩ := move
        exact ⟨q, hq, now⟩
      have small : (p :: xs).length ≤ 6 := by rw [List.length_cons]; omega
      obtain ⟨q, hq, next⟩ := block_until_six (put_cover sub p) small now move
      exact ⟨q, hq, ih (put_cover sub p) (by rw [List.length_cons]; omega) now next⟩
    · exact Or.inl (fun r hr => move ⟨r, hr⟩)

theorem survive_seven : Survive 7 Vacant Vacant := by
  have empty : ∀ i, Vacant i → i ∈ ([] : List Cell) := fun _ h => False.elim h
  exact survive_until_seven empty (by simp) vacant_no_win (short_quiet empty (by simp))

theorem cannot_force_seven : ¬ Forces 7 Vacant Vacant :=
  fun h => not_survive_iff_forces.mpr h survive_seven

theorem any_first_reply (p q : Cell) : Survive 6 (One p) (One q) := by
  have sub : ∀ i, One p i → i ∈ [p] := put_cover (xs := []) (fun _ h => False.elim h) p
  exact survive_until_seven sub (by simp) (one_no_win p) (short_quiet sub (by simp))

end Cube5

import Cube5.Certificate

namespace Cube5.Certificate

private theorem won_iff {xs : List Cell} : wins xs = true ↔ Win (On xs) := by
  simp [wins, Win, On]

private theorem clear_iff {xs : List Cell} : wins xs = false ↔ ¬ Win (On xs) := by
  rw [← won_iff]; simp

private theorem legal_iff {xs ys : List Cell} {p : Cell} :
    free xs ys p = true ↔ Free (On xs) (On ys) p := by
  simp [free, Free, On]

/-- With at least one mark consumed per attack, complete finite trees suffice.
    Shorter proofs may also use forced blocks, pairs, and reused subtrees. -/
private theorem complete_aux {n : Nat} {xs ys : List Cell}
    (openCells : List Cell) (covers : ∀ p, Free (On xs) (On ys) p → p ∈ openCells)
    (bound : openCells.length ≤ n) (safe : Safe (On xs) (On ys)) :
    ∃ cert, check cert xs ys = true := by
  induction n generalizing xs ys openCells with
  | zero =>
    have empty : openCells = [] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨.finish, ?_⟩
    rw [check, clear_iff.mpr safe.noWin]
    simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, List.all_eq_true]
    right
    intro p _
    have no : free xs ys p ≠ true := by
      intro yes
      have seen := covers p (legal_iff.mp yes)
      simp [empty] at seen
    simp [no]
  | succ n ih =>
    by_cases done : Win (On ys)
    · exact ⟨.finish, by simp [check, clear_iff.mpr safe.noWin, won_iff.mpr done]⟩
    have can (p : Cell) : ∃ pair : Cell × Certificate,
        (!free xs ys p || (if (List.finRange 125).any (free (p :: xs) ys) then
          free (p :: xs) ys pair.1 && pair.2.check (p :: xs) (pair.1 :: ys)
        else !wins (p :: xs))) = true := by
      by_cases hp : Free (On xs) (On ys) p
      · have real : free xs ys p = true := decide_eq_true hp
        obtain ⟨clear, step⟩ := safe.step done hp
        rw [put_on] at clear step
        rcases step with full | ⟨q, hq, cont⟩
        · have none : ¬ (List.finRange 125).any (free (p :: xs) ys) = true := by
            intro h
            obtain ⟨q, _, hit⟩ := List.any_eq_true.mp h
            exact full q (legal_iff.mp hit)
          refine ⟨(0,.finish), ?_⟩
          have miss : wins (p :: xs) = false := clear_iff.mpr clear
          rw [if_neg none, miss]
          simp
        rw [put_on] at cont
        have smaller (r : Cell) (hr : Free (On (p :: xs)) (On (q :: ys)) r) :
            r ∈ openCells.erase p := by
          apply (List.mem_erase_of_ne (fun e => hr.1 (List.mem_cons.mpr (.inl e)))).mpr
          exact covers r ⟨fun h => hr.1 (List.mem_cons_of_mem _ h),
            fun h => hr.2 (List.mem_cons_of_mem _ h)⟩
        have shorter : (openCells.erase p).length ≤ n := by
          rw [List.length_erase_of_mem (covers p hp)]
          omega
        obtain ⟨child, ok⟩ := ih (openCells.erase p) smaller shorter cont
        have legal : free (p :: xs) ys q = true := legal_iff.mpr hq
        have found : (List.finRange 125).any (free (p :: xs) ys) = true := List.any_eq_true.mpr ⟨q, in_board q, legal⟩
        refine ⟨(q, child), ?_⟩
        simp only [found, if_true, legal, ok, Bool.and_true, Bool.or_true]
      · have occupied : free xs ys p = false := by simp [← Bool.not_eq_true, legal_iff, hp]
        exact ⟨(0, .finish), by simp [occupied]⟩
    let moves := fun p => Classical.choose (can p)
    refine ⟨.split (fun p => (moves p).1) (fun p => (moves p).2), ?_⟩
    rw [check, Bool.and_eq_true, List.all_eq_true]
    exact ⟨by simp [clear_iff.mpr safe.noWin],
      fun p _ => Classical.choose_spec (can p)⟩

theorem complete {xs ys : List Cell} (safe : Safe (On xs) (On ys)) :
    ∃ cert, check cert xs ys = true :=
  complete_aux (n := 125) (List.finRange 125) (fun i _ => in_board i) (by simp) safe

theorem exact_criterion {xs ys : List Cell} :
    (∃ cert, check cert xs ys = true) ↔ Safe (On xs) (On ys) :=
  ⟨fun ⟨_, h⟩ => sound h, complete⟩

theorem empty_criterion :
    (∃ cert, check cert [] [] = true) ↔ ∀ p, DrawAt p := by
  have empty : On [] = Vacant := by funext p; simp [On, Vacant]
  rw [exact_criterion, empty, strategy_iff_draws]

end Cube5.Certificate

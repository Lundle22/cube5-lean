import Cube5.Strategy

/-!
When O is one move from a win, X must use the winning point. This reduction
requires checking that X cannot win first, including away from that point.
-/

namespace Cube5.Counter

variable {a b : Marks} {h p : Cell}

/-- Any different X move leaves h free for an immediate, legal O win. -/
theorem deviation (clear : ∀ i, Free a b i → ¬ Win (Put a i))
    (gap : Free a b h) (finish : Win (Put b h))
    (legal : Free a b p) (away : p ≠ h) :
    ¬ Win (Put a p) ∧ Free (Put a p) b h ∧ Win (Put b h) ∧ Safe (Put a p) (Put b h) := by
  have now := clear p legal
  have reply : Free (Put a p) b h := ⟨fun hit => hit.elim (Ne.symm away) gap.1, gap.2⟩
  exact ⟨now, reply, finish, Safe.of_step now (Or.inl finish)⟩

/-- The sole branch that needs a continuation is X at h. Its defense may
    be a draw on a full board or a single legal O reply for every horizon. -/
theorem forced (clear : ∀ i, Free a b i → ¬ Win (Put a i))
    (unfinished : ¬ Win b) (gap : Free a b h) (finish : Win (Put b h)) :
    Safe a b ↔ ((∀ q, ¬ Free (Put a h) b q) ∨
      ∃ q, Free (Put a h) b q ∧ Safe (Put a h) (Put b q)) := by
  constructor
  · exact fun safe => (safe.step unfinished gap).2
  intro cont
  have noWin : ¬ Win a := fun win => clear h gap (win_mono (fun _ hit => Or.inr hit) win)
  apply Safe.of_step noWin
  right
  intro p hp
  by_cases eq : p = h
  · subst p
    exact ⟨clear h gap, cont⟩
  obtain ⟨now, legal, _, safe⟩ := deviation clear gap finish hp eq
  exact ⟨now, Or.inr ⟨h, legal, safe⟩⟩

/-- With another free cell there is no full-board exception. -/
theorem forced_reply (clear : ∀ i, Free a b i → ¬ Win (Put a i))
    (unfinished : ¬ Win b) (gap : Free a b h) (finish : Win (Put b h))
    (room : ∃ q, Free (Put a h) b q) :
    Safe a b ↔ ∃ q, Free (Put a h) b q ∧ Safe (Put a h) (Put b q) := by
  obtain ⟨q, free⟩ := room
  rw [forced clear unfinished gap finish]
  exact ⟨fun choices => choices.resolve_left (fun full => full q free), Or.inr⟩

/-- Four O marks on a line d, missing h, cannot already win a different line. -/
private theorem four_unfinished {d : List Cell} (line : d ∈ lines) (hole : h ∈ d)
    (marks : ∀ i, b i ↔ i ∈ d ∧ i ≠ h) : ¬ Win b := by
  rintro ⟨l, hl, filled⟩
  by_cases eq : l = d
  · subst l
    exact ((marks h).mp (filled h hole)).2 rfl
  obtain ⟨len, nd⟩ := line_cells l hl
  match l with
  | [] | [_] => simp at len
  | i :: j :: rest =>
    have hi : i ∈ i :: j :: rest := by simp
    have hj : j ∈ i :: j :: rest := by simp
    have same := lines_intersect_at_most_once hl line eq hi
      ((marks i).mp (filled i hi)).1 hj ((marks j).mp (filled j hj)).1
    exact (List.nodup_cons.mp nd).1 (by simp [same])

def fourX : Marks := fun i => i ∈ ([7, 8, 9, 10] : List Cell)

def fourO : Marks := fun i => i ∈ ([62, 0, 124, 31] : List Cell)

def diagonals : List (List Cell) :=
  [[0, 31, 62, 93, 124], [4, 33, 62, 91, 120],
   [20, 41, 62, 83, 104], [24, 43, 62, 81, 100]]

/-- Each of the 109 lines lacks two distinct X marks. -/
theorem fourX_clear (p : Cell) : ¬ Win (Put fourX p) := by
  have holes : ∀ l ∈ lines, ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ ¬ fourX i ∧ ¬ fourX j := by
    unfold fourX
    decide +kernel
  rintro ⟨l, hl, filled⟩
  obtain ⟨i, hi, j, hj, ne, mi, mj⟩ := holes l hl
  exact ne (((filled i hi).resolve_right mi).trans ((filled j hj).resolve_right mj).symm)

/-- Any one hole on any of the four space diagonals, with the same X marks.
    Cell 1 witnesses that O has room to move after the block. -/
theorem diagonal {d : List Cell} (diag : d ∈ diagonals) (hole : h ∈ d)
    (marks : ∀ i, b i ↔ i ∈ d ∧ i ≠ h) :
    Safe fourX b ↔ ∃ q, Free (Put fourX h) b q ∧ Safe (Put fourX h) (Put b q) := by
  have checked : ∀ l ∈ diagonals, l ∈ lines ∧ 1 ∉ l ∧ ∀ i ∈ l, ¬ fourX i := by
    unfold fourX
    decide +kernel
  obtain ⟨line, spare, separate⟩ := checked d diag
  have gap : Free fourX b h := ⟨separate h hole, fun t => ((marks h).mp t).2 rfl⟩
  have win : Win (Put b h) := by
    refine ⟨d, line, ?_⟩
    intro i hi
    by_cases eq : i = h
    · exact Or.inl eq
    · exact Or.inr ((marks i).mpr ⟨hi, eq⟩)
  apply forced_reply (fun i _ => fourX_clear i) (four_unfinished line hole marks) gap win
  have diff : (1 : Cell) ≠ h := fun eq => spare (eq.symm ▸ hole)
  have clear : ¬ fourX 1 := by unfold fourX; decide +kernel
  exact ⟨1, fun t => t.elim diff clear, fun t => spare ((marks 1).mp t).1⟩

/-- Each legal deviation lets O end the game by playing 93. -/
theorem deviate93 (legal : Free fourX fourO p) (away : p ≠ 93) :
    ¬ Win (Put fourX p) ∧ Free (Put fourX p) fourO 93 ∧
      Win (Put fourO 93) ∧ Safe (Put fourX p) (Put fourO 93) := by
  apply deviation (fun i _ => fourX_clear i) _ _ legal away
  · unfold Free fourX fourO
    decide +kernel
  · unfold Win Put fourO
    decide +kernel

/-- The worked position after X plays 7, 8, 9, 10 and O plays 62, 0, 124, 31.
    Exactly the X move at 93 remains to be defended. -/
theorem forced93 :
    Safe fourX fourO ↔ ∃ q, Free (Put fourX 93) fourO q ∧
      Safe (Put fourX 93) (Put fourO q) := by
  apply diagonal (d := [0, 31, 62, 93, 124]) (by decide +kernel) (by decide +kernel)
  unfold fourO
  decide +kernel

end Cube5.Counter

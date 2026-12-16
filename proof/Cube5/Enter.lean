import Cube5.Diagonal
import Cube5.Delay

namespace Cube5

open Delay

namespace Enter

abbrev axis : List Cell := [0,31,62,93,124]
abbrev inner : List Cell := [31,93]
abbrev base : Marks := On [124,0,62]

/-- The X history consists of distinct cells off the space diagonal. -/
def Clear (xs : List Cell) : Prop := xs.Nodup ∧ ∀ i ∈ axis, i ∉ xs

/-- O4 must stop a winning move if one exists. Otherwise O takes 31. -/
def Fourth (xs : List Cell) (h : Cell) : Prop :=
  Gap (On xs) base h ∨ (h = 31 ∧ Quiet (On xs) base)

theorem Clear.cons {xs : List Cell} (c : Clear xs) {i : Cell}
    (fresh : i ∉ xs) (off : i ∉ axis) : Clear (i :: xs) := by
  refine ⟨List.nodup_cons.mpr ⟨fresh, c.1⟩, ?_⟩
  intro j hj hit
  rcases List.mem_cons.mp hit with rfl | old
  · exact off hj
  · exact c.2 j hj old

theorem off_axis {p : Cell} (outside : ¬ base p) (away : p ∉ inner) : p ∉ axis := by
  simp only [base, On, inner, axis, List.mem_cons, List.not_mem_nil, or_false, not_or]
    at outside away ⊢
  exact ⟨outside.2.1, away.1, outside.2.2, away.2, outside.1⟩

end Enter

open Enter

/-- The five possible handoffs, indexed by the first X move on the diagonal.
    X histories are newest first. An Answer is a legal reply and a defense
    after it, or a full board. -/
structure EnterCases : Prop where
  thirdCorner : ∀ xs, xs.length = 2 → Clear xs →
    Safe (On (124 :: xs)) (On [31,0,62])
  thirdInner : ∀ xs, xs.length = 2 → Clear xs → ∀ i ∈ inner,
    Safe (On (i :: xs)) base
  fourth : ∀ xs, xs.length = 3 → Clear xs → ∀ i ∈ inner,
    Answer (On (i :: xs)) base
  fifth : ∀ xs, xs.length = 4 → Clear xs → ∀ h, Fourth xs h →
    ∀ i ∈ inner, i ≠ h → Answer (On (i :: xs)) (Put base h)
  sixth : ∀ xs, xs.length = 4 → Clear xs → ∀ h, Gap (On xs) base h →
    h ∉ inner → ∀ y, Free (On xs) (Put base h) y → y ∉ axis →
    Answer (On (93 :: y :: xs)) (Put (Put base h) 31)

namespace Enter

variable {xs : List Cell} {h y : Cell}

/-- After a forced block, the old line still witnesses a gap when O's block
    is ignored. Until six X marks there cannot be a different gap. -/
theorem quiet_after_block (len : xs.length = 4) (gap : Gap (On xs) base h)
    (legal : Free (On xs) (Put base h) y) (clear : ¬ Win (Put (On xs) y)) :
    Quiet (Put (On xs) y) (Put base h) := by
  intro q hq win
  have old : Win (Put (Put (On xs) y) h) :=
    win_mono (fun _ hit => Or.imp_right Or.inr hit) gap.2
  have empty : ¬ Put (On xs) y h :=
    fun e => e.elim (fun eq => legal.2 (.inl eq.symm)) gap.1.1
  have size : (y :: xs).length ≤ 6 := by simp [len]
  have covers := put_cover (a := On xs) (xs := xs) (fun _ hi => hi) y
  exact hq.2 (.inl (gap_unique covers size hq.1 empty win old clear))

private theorem fourth_move (len : xs.length = 4) (c : Clear xs) :
    ∃ q, Free (On xs) base q ∧ Fourth xs q ∧ Quiet (On xs) (Put base q) := by
  by_cases danger : ∃ q, Gap (On xs) base q
  · obtain ⟨q, g⟩ := danger
    refine ⟨q, g.1, .inl g, ?_⟩
    intro i hi win
    have bound : xs.length ≤ 6 := by omega
    have safe := on_short (xs := xs) (by omega)
    exact hi.2 (.inl (gap_unique (fun _ e => e) bound hi.1 g.1.1 win g.2 safe))
  · have quiet : Quiet (On xs) base := fun i hi win => danger ⟨i, hi, win⟩
    refine ⟨31, ⟨c.2 31 (by decide), by unfold base On; decide⟩, .inr ⟨rfl, quiet⟩, ?_⟩
    exact fun i hi => quiet i ⟨hi.1, fun e => hi.2 (.inr e)⟩

private theorem complete {a b : Marks} {q : Cell} (clear : ¬ Win a)
    (free : Free a b q) (won : Win (Put b q)) : Answer a b :=
  .inr ⟨q, free, Safe.of_step clear (.inl won)⟩

private theorem win93 : Win (Put (Put base 31) 93) := by
  unfold Win Put base On
  decide +kernel

private theorem win31 : Win (Put (Put base 93) 31) := by
  unfold Win Put base On
  decide +kernel

private theorem finish_fifth (c : Clear xs) (away : y ∉ inner)
    (inside : h ∈ inner) (clear : ¬ Win (Put (On xs) y)) :
    Answer (Put (On xs) y) (Put base h) := by
  have free (i : Cell) (hi : i ∈ inner) (onLine : i ∈ axis) : ¬ Put (On xs) y i :=
    fun e => e.elim (fun eq => away (eq ▸ hi)) (c.2 i onLine)
  simp only [inner, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl
  · exact complete clear ⟨free 93 (by decide) (by decide), by unfold Put base On; decide⟩ win93
  · exact complete clear ⟨free 31 (by decide) (by decide), by unfold Put base On; decide⟩ win31

-- O4 blocked off the diagonal. No new X threat can interrupt O5 = 31.
private theorem after_block (cases : EnterCases) (len : xs.length = 4) (c : Clear xs)
    (g : Gap (On xs) base h) (out : h ∉ inner)
    (legal : Free (On xs) (Put base h) y) (off : y ∉ axis)
    (clear : ¬ Win (Put (On xs) y)) :
    Answer (Put (On xs) y) (Put base h) := by
  have fresh (i : Cell) (hi : i ∈ axis) : ¬ Put (On xs) y i :=
    fun e => e.elim (fun eq => off (eq ▸ hi)) (c.2 i hi)
  have unused (i : Cell) (hi : i ∈ inner) (old : ¬ base i) : ¬ Put base h i :=
    fun e => e.elim (fun eq => out (eq ▸ hi)) old
  refine .inr ⟨31, ⟨fresh 31 (by decide), unused 31 (by decide) (by unfold base On; decide)⟩,
    Safe.of_step clear (.inr ?_)⟩
  intro z hz
  have now := quiet_after_block len g legal clear z ⟨hz.1, fun e => hz.2 (.inr e)⟩
  refine ⟨now, ?_⟩
  by_cases block : z = 93
  · subst z
    rw [put_on, put_on]
    exact cases.sixth xs len c h g out y legal off
  · have gap : Free (Put (Put (On xs) y) z) (Put (Put base h) 31) 93 := by
      refine ⟨fun e => e.elim (Ne.symm block) (fresh 93 (by decide)), ?_⟩
      exact fun e => e.elim (by decide) (unused 93 (by decide) (by unfold base On; decide))
    have finish : Win (Put (Put (Put base h) 31) 93) :=
      win_mono (fun _ e => Or.imp_right (Or.imp_right Or.inr) e) win93
    exact complete now gap finish

private theorem fourth_answer (cases : EnterCases) (len : xs.length = 4) (c : Clear xs) :
    Answer (On xs) base := by
  obtain ⟨h, free, choice, quiet⟩ := fourth_move len c
  refine .inr ⟨h, free, Safe.of_step (on_short (by omega)) (.inr ?_)⟩
  intro y legal
  have clear := quiet y legal
  refine ⟨clear, ?_⟩
  by_cases hit : y ∈ inner
  · rw [put_on]
    exact cases.fifth xs len c h choice y hit (fun e => legal.2 (.inl e))
  by_cases inside : h ∈ inner
  · exact finish_fifth c hit inside clear
  have g : Gap (On xs) base h := by
    rcases choice with g | ⟨rfl, _⟩
    · exact g
    · exact False.elim (inside (by decide))
  exact after_block cases len c g inside legal (off_axis (fun e => legal.2 (.inr e)) hit) clear

private theorem third_safe (cases : EnterCases) (len : xs.length = 3) (c : Clear xs) :
    Safe (On xs) base := by
  apply Safe.of_step (on_short (by omega))
  right
  intro i legal
  rw [put_on]
  have four : (i :: xs).length = 4 := by simp [len]
  refine ⟨on_short (by omega), ?_⟩
  by_cases hit : i ∈ inner
  · exact cases.fourth xs len c i hit
  exact fourth_answer cases four (c.cons legal.1 (off_axis legal.2 hit))

end Enter

/-- After O2 = 0, O3 takes 124 if available. O4 makes a four unless
    forced to block elsewhere. In that case O5 makes the four. -/
theorem aligned_of_enter (cases : EnterCases) : OutsideAligned := by
  intro p x ne hp hx
  have c : Clear [x,p] :=
    Clear.cons (Clear.cons (xs := []) ⟨by simp, by simp⟩ (by simp) hp)
      (by simpa using ne) hx
  apply short_step (by simp)
  intro i fresh legal
  by_cases corner : i = 124
  · subst i
    refine ⟨31, ?_, by decide, cases.thirdCorner [x,p] rfl c⟩
    exact fun hit => (List.mem_cons.mp hit).elim (by decide) (c.2 31 (by decide))
  refine ⟨124, ?_, by decide, ?_⟩
  · exact fun hit => (List.mem_cons.mp hit).elim (Ne.symm corner) (c.2 124 (by decide))
  by_cases hit : i ∈ inner
  · exact cases.thirdInner [x,p] rfl c i hit
  have outside : ¬ base i :=
    fun e => (List.mem_cons.mp e).elim corner legal
  exact Enter.third_safe cases rfl (c.cons fresh (off_axis outside hit))

theorem outside_of_enter (cases : EnterCases) : OutsideDefense :=
  outside_of_aligned (aligned_of_enter cases)

end Cube5

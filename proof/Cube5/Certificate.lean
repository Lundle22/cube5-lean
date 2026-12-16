import Cube5.Opening
import Cube5.Pairing
import Cube5.Counter

namespace Cube5

/-- A harder reference board may contain attacker marks missing in the live
    game. Playing at such a point is a pass on the reference board. -/
theorem Safe.less_attack {a b c : Marks} (h : Safe a b)
    (less : ∀ i, c i → a i) : Safe c b := by
  intro n
  induction n generalizing a b c with
  | zero => exact fun w => h.noWin (win_mono less w)
  | succ n ih =>
    refine ⟨fun w => h.noWin (win_mono less w), ?_⟩
    by_cases done : Win b
    · exact Or.inl done
    right
    intro p hp
    by_cases ghost : a p
    · have next : ∀ i, Put c p i → a i := by
        intro i hi
        rcases hi with rfl | old
        · exact ghost
        · exact less i old
      refine ⟨fun w => h.noWin (win_mono next w), ?_⟩
      by_cases choice : ∃ q, Free (Put c p) b q
      · obtain ⟨q, hq⟩ := choice
        exact .inr ⟨q, hq, (ih h next).more_defense (fun _ hit => Or.inr hit)⟩
      · exact .inl (fun q hq => choice ⟨q, hq⟩)
    have next : ∀ i, Put c p i → Put a p i := fun i hit => hit.imp_right (less i)
    obtain ⟨now, full | ⟨q, hq, cont⟩⟩ := h.step done (p := p) ⟨ghost, hp.2⟩
    · have terminal : Safe (Put a p) b := by
        apply Safe.of_step now
        exact Or.inr (fun q hq => (full q hq).elim)
      refine ⟨fun w => now (win_mono next w), ?_⟩
      by_cases choice : ∃ q, Free (Put c p) b q
      · obtain ⟨q, hq⟩ := choice
        exact .inr ⟨q, hq, (ih terminal next).more_defense (fun _ hit => Or.inr hit)⟩
      · exact .inl (fun q hq => choice ⟨q, hq⟩)
    · exact ⟨fun w => now (win_mono next w),
        .inr ⟨q, ⟨fun hit => hq.1 (next q hit), hq.2⟩, ih cont next⟩⟩

/-- Finite proofs. A split supplies a reply and a continuation for each
    possible X cell. The verifier decides which entries must be visited. -/
inductive Certificate where
  | finish
  | pairs (mate : Cell → Cell)
  | harder (xs ys : List Cell) (child : Certificate)
  | force (h q : Cell) (child : Certificate)
  | split (reply : Cell → Cell) (next : Cell → Certificate)

namespace Certificate

def wins (xs : List Cell) : Bool :=
  decide (∃ l ∈ lines, ∀ p ∈ l, p ∈ xs)

def free (xs ys : List Cell) (p : Cell) : Bool :=
  decide (p ∉ xs ∧ p ∉ ys)

def paired (mate : Cell → Cell) (xs ys : List Cell) : Bool :=
  decide ((∀ p ∈ xs, p ∉ ys) ∧ ∀ l ∈ lines, (∃ x ∈ l, x ∈ ys) ∨
    ∃ x ∈ l, mate x ∈ l ∧ mate x ≠ x ∧ mate (mate x) = x ∧
      (x ∉ xs ∧ x ∉ ys) ∧ (mate x ∉ xs ∧ mate x ∉ ys))

/-- For each line, find a block or two distinct missing attacker marks.
    This visits the 109 lines once, independent of the number of free cells. -/
def protectedLines (xs ys : List Cell) : Bool :=
  decide (∀ l ∈ lines, ∃ i ∈ l, i ∉ xs ∧
    (i ∈ ys ∨ ∃ j ∈ l, j ≠ i ∧ j ∉ xs))

theorem protected_quiet {xs ys : List Cell} (h : protectedLines xs ys = true) :
    Quiet (On xs) (On ys) := by
  rw [protectedLines, decide_eq_true_eq] at h
  rintro p hp ⟨l, hl, full⟩
  obtain ⟨i, hi, miss, other⟩ := h l hl
  have eq := (full i hi).resolve_right miss
  rcases other with blocked | ⟨j, hj, ne, absent⟩
  · exact hp.2 (eq ▸ blocked)
  · exact ne (((full j hj).resolve_right absent).trans eq.symm)

def check : Certificate → List Cell → List Cell → Bool
  | .finish, xs, ys =>
    !wins xs && (wins ys || (List.finRange 125).all fun p => !free xs ys p)
  | .pairs mate, xs, ys => paired mate xs ys
  | .harder as bs child, xs, ys =>
    decide ((∀ p ∈ xs, p ∈ as) ∧ ∀ p ∈ bs, p ∈ ys) && child.check as bs
  | .force h q child, xs, ys =>
    free xs ys h && wins (h :: ys) && free (h :: xs) ys q &&
      protectedLines xs ys &&
      child.check (h :: xs) (q :: ys)
  | .split reply next, xs, ys =>
    !wins xs && (List.finRange 125).all fun p =>
      !free xs ys p || (if (List.finRange 125).any (free (p :: xs) ys) then
        free (p :: xs) ys (reply p) && (next p).check (p :: xs) (reply p :: ys)
      else !wins (p :: xs))

private theorem yes (xs : List Cell) : wins xs = true ↔ Win (On xs) := by
  unfold wins Win On
  simp

private theorem no (xs : List Cell) : (!wins xs) = true ↔ ¬ Win (On xs) := by
  rw [← yes]
  simp

private theorem legal (xs ys : List Cell) (p : Cell) :
    free xs ys p = true ↔ Free (On xs) (On ys) p := by
  unfold free Free On
  simp

private theorem choose {xs ys : List Cell} {p : Cell} {b : Bool}
    (hp : Free (On xs) (On ys) p) (good : (!free xs ys p || b) = true) :
    b = true := by simpa [(legal _ _ _).mpr hp] using good

theorem sound {cert : Certificate} {xs ys : List Cell}
    (accept : check cert xs ys = true) : Safe (On xs) (On ys) := by
  induction cert generalizing xs ys with
  | finish =>
    rw [check, Bool.and_eq_true, no, Bool.or_eq_true, yes, List.all_eq_true] at accept
    apply Safe.of_step accept.1
    apply accept.2.imp_right
    intro full p hp
    have bad := full p (in_board p)
    simp [(legal _ _ _).mpr hp] at bad
  | pairs mate =>
    rw [check, paired, decide_eq_true_eq] at accept
    exact Paired.safe (mate := mate) accept.2 accept.1
  | harder as bs child ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at accept
    exact ((ih accept.2).less_attack accept.1.1).more_defense accept.1.2
  | force h q child ih =>
    simp only [check, Bool.and_eq_true, legal, yes] at accept
    obtain ⟨⟨⟨⟨gap, finish⟩, reply⟩, all⟩, cont⟩ := accept
    have clear := protected_quiet all
    have now := (ih cont).noWin
    apply Safe.of_step (a := On xs) (fun w => now (win_mono (fun i hi => List.mem_cons_of_mem h hi) w))
    right
    intro p hp
    by_cases eq : p = h
    · subst p
      rw [put_on]
      exact ⟨now, .inr ⟨q, reply, by rw [put_on]; exact ih cont⟩⟩
    rw [← put_on] at finish
    have dev := Counter.deviation clear gap finish hp eq
    exact ⟨dev.1, .inr ⟨h, dev.2.1, dev.2.2.2⟩⟩
  | split reply next ih =>
    rw [check, Bool.and_eq_true, no, List.all_eq_true] at accept
    apply Safe.of_step accept.1
    right
    intro p hp
    rw [put_on]
    have branch := choose hp (accept.2 p (in_board p))
    split at branch
    · rw [Bool.and_eq_true, legal] at branch
      have cont := ih p branch.2
      exact ⟨cont.noWin, .inr ⟨_, branch.1, by rw [put_on]; exact cont⟩⟩
    · rename_i none
      refine ⟨(no _).mp branch, .inl ?_⟩
      intro q hq
      exact none (List.any_eq_true.mpr ⟨q, in_board q, (legal _ _ _).mpr hq⟩)

end Certificate
end Cube5

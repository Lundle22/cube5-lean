import Cube5.Game

namespace Cube5

/-- Every line is blocked or contains a free two-cycle of the same function.
    Two such cycles sharing a cell coincide. No condition is needed on the
    value of mate at an unreserved cell. -/
def Paired (mate : Cell → Cell) (a b : Marks) : Prop :=
    ∀ l ∈ lines, (∃ x ∈ l, b x) ∨
        ∃ x ∈ l, mate x ∈ l ∧ mate x ≠ x ∧ mate (mate x) = x ∧
            Free a b x ∧ Free a b (mate x)

variable {mate : Cell → Cell} {a b : Marks}

theorem Paired.noWin (h : Paired mate a b) (disjoint : ∀ x, a x → ¬ b x) :
    ¬ Win a := by
    rintro ⟨l, hl, filled⟩
    rcases h l hl with ⟨x, hx, blocked⟩ | ⟨x, hx, _, _, _, fx, _⟩
    · exact disjoint x (filled x hx) blocked
    · exact fx.1 (filled x hx)

/-- One move cannot fill both holes of any reserved pair. -/
theorem Paired.noWinAfter (h : Paired mate a b) {p : Cell} (hp : Free a b p)
    (disjoint : ∀ x, a x → ¬ b x) : ¬ Win (Put a p) := by
    rintro ⟨l, hl, filled⟩
    rcases h l hl with ⟨x, hx, blocked⟩ | ⟨x, hx, hy, ne, _, fx, fy⟩
    · rcases filled x hx with eq | taken
      · exact hp.2 (eq ▸ blocked)
      · exact disjoint x taken blocked
    · have xp := (filled x hx).resolve_right fx.1
      have yp := (filled _ hy).resolve_right fy.1
      exact ne (yp.trans xp.symm)

/-- The same table works on the next turn. If the attack does not hit
    a reserved pair, any free reply can only block more lines. -/
theorem Paired.reply (h : Paired mate a b) {p q : Cell}
    (answer : Free (Put a p) b (mate p) → q = mate p) :
    Paired mate (Put a p) (Put b q) := by
    intro l hl
    rcases h l hl with ⟨x, hx, blocked⟩ | ⟨x, hx, hy, ne, back, fx, fy⟩
    · exact Or.inl ⟨x, hx, Or.inr blocked⟩
    by_cases xp : x = p
    · subst p
      have eq := answer ⟨fun taken => taken.elim ne fy.1, fy.2⟩
      exact Or.inl ⟨_, hy, Or.inl eq.symm⟩
    by_cases yp : mate x = p
    · subst p
      rw [back] at answer
      have eq := answer ⟨fun taken => taken.elim xp fx.1, fx.2⟩
      exact Or.inl ⟨x, hx, Or.inl eq.symm⟩
    by_cases xq : x = q
    · exact Or.inl ⟨x, hx, Or.inl xq⟩
    by_cases yq : mate x = q
    · exact Or.inl ⟨_, hy, Or.inl yq⟩
    exact Or.inr ⟨x, hx, hy, ne, back,
        ⟨fun t => t.elim xp fx.1, fun t => t.elim xq fx.2⟩,
        ⟨fun t => t.elim yp fy.1, fun t => t.elim yq fy.2⟩⟩

/-- An attacker cannot win at any horizon against the pairing strategy. -/
theorem Paired.safe (h : Paired mate a b) (disjoint : ∀ x, a x → ¬ b x) :
    Safe a b := by
    intro n
    induction n generalizing a b with
    | zero => exact h.noWin disjoint
    | succ n ih =>
        refine ⟨h.noWin disjoint, Or.inr ?_⟩
        intro p hp
        refine ⟨h.noWinAfter hp disjoint, ?_⟩
        by_cases available : ∃ q, Free (Put a p) b q
        · right
          obtain ⟨q, hq, answer⟩ :
              ∃ q, Free (Put a p) b q ∧ (Free (Put a p) b (mate p) → q = mate p) := by
              by_cases can : Free (Put a p) b (mate p)
              · exact ⟨mate p, can, fun _ => rfl⟩
              · obtain ⟨q, fresh⟩ := available
                exact ⟨q, fresh, fun possible => False.elim (can possible)⟩
          refine ⟨q, hq, ih (h.reply answer) ?_⟩
          intro x ax bx
          rcases bx with rfl | old
          · exact hq.1 ax
          rcases ax with rfl | taken
          · exact hp.2 old
          · exact disjoint x taken old
        · exact Or.inl (fun q free => available ⟨q, free⟩)

/-- Removing attacker marks preserves all the same free pairs. -/
theorem Paired.restrict (h : Paired mate a b) {a' : Marks}
    (sub : ∀ x, a' x → a x) : Paired mate a' b := by
    intro l hl
    rcases h l hl with blocked | ⟨x, hx, hy, ne, back, fx, fy⟩
    · exact Or.inl blocked
    · exact Or.inr ⟨x, hx, hy, ne, back,
          ⟨fun t => fx.1 (sub x t), fx.2⟩, ⟨fun t => fy.1 (sub _ t), fy.2⟩⟩

/-! A continuation of the worked example in CUBE_PROOF.md, numbered x + 5y + 25z.
    The first ten attacker cells below form one possible X history. Leaving
    one extra cell in the list proves the same result for all eleven omissions. -/
namespace TenTurns

def xPool : List Cell := [7, 8, 9, 10, 93, 74, 109, 114, 121, 122, 123]

def oMoves : List Cell := [62, 0, 124, 31, 33, 91, 84, 40, 23, 101]

/-- Entry i is the cell to play in response to i. Unused entries point to themselves. -/
private def table : Array Cell := #[
    0, 16, 17, 53, 28, 6, 5, 7, 8, 9, 10, 61, 20,
    14, 13, 18, 1, 2, 15, 24, 12, 96, 47, 23, 19, 26,
    25, 52, 4, 79, 80, 31, 37, 33, 39, 85, 38, 32, 36,
    34, 40, 119, 92, 118, 94, 120, 49, 22, 72, 46, 51, 50,
    27, 3, 69, 59, 66, 107, 68, 55, 70, 11, 62, 88, 89,
    67, 56, 65, 58, 54, 60, 73, 48, 71, 74, 90, 78, 82,
    76, 29, 30, 99, 77, 98, 84, 35, 87, 86, 63, 64, 75,
    91, 42, 93, 44, 97, 21, 95, 83, 81, 110, 101, 117, 113,
    108, 106, 105, 57, 104, 109, 100, 112, 111, 103, 114, 116, 115,
    102, 43, 41, 45, 121, 122, 123, 124]

def partner (p : Cell) : Cell := table[p.val]'(by exact p.isLt)

theorem liveCount :
    (lines.filter fun l => !(l.any fun p => oMoves.contains p)).length = 52 := by
    decide +kernel

theorem defenderHasNotWon : ¬ Win (fun p => p ∈ oMoves) := by
    unfold Win
    decide +kernel

set_option maxHeartbeats 2000000 in
theorem checkedPairs :
    Paired partner (fun p => p ∈ xPool) (fun p => p ∈ oMoves) := by
    unfold Paired Free
    decide +kernel

theorem safeForPool {x : Marks} (sub : ∀ p, x p → p ∈ xPool) :
    Safe x (fun p => p ∈ oMoves) := by
    have separate : ∀ p ∈ xPool, p ∉ oMoves := by decide +kernel
    exact (checkedPairs.restrict sub).safe (fun p hp => separate p (sub p hp))

theorem safeAfterTen :
    Safe (fun p => p ∈ [7, 8, 9, 10, 93, 74, 109, 114, 121, 122])
        (fun p => p ∈ oMoves) := by
    apply safeForPool
    intro p hp
    exact List.mem_append_left [123] hp

end TenTurns
end Cube5

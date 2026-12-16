import Cube5.Geometry

namespace Cube5

/-- A move has to be outside both sets of marks. -/
def Free (a b : Marks) (p : Cell) : Prop := ¬ a p ∧ ¬ b p

def Put (a : Marks) (p : Cell) : Marks := fun i => i = p ∨ a i

def Vacant : Marks := fun _ => False

/-- The attacker moves first in this position. Check its win before allowing a reply.
    If no move remains after the attack, the game is a draw. -/
def Survive : Nat → Marks → Marks → Prop
  | 0, a, _ => ¬ Win a
  | n+1, a, b => ¬ Win a ∧ (Win b ∨ ∀ p, Free a b p → ¬ Win (Put a p) ∧
      ((∀ q, ¬ Free (Put a p) b q) ∨
       ∃ q, Free (Put a p) b q ∧ Survive n (Put a p) (Put b q)))

def Safe (a b : Marks) : Prop := ∀ n, Survive n a b

theorem Safe.noWin {a b : Marks} (h : Safe a b) : ¬ Win a :=
  h 0

theorem Safe.of_step {a b : Marks}
    (noWin : ¬ Win a)
    (step : Win b ∨ ∀ p, Free a b p → ¬ Win (Put a p) ∧
      ((∀ q, ¬ Free (Put a p) b q) ∨
       ∃ q, Free (Put a p) b q ∧ Safe (Put a p) (Put b q))) :
    Safe a b := by
  intro n
  cases n with
  | zero => exact noWin
  | succ n =>
    refine ⟨noWin, ?_⟩
    rcases step with won | next
    · exact Or.inl won
    right
    intro p hp
    obtain ⟨safe, full | ⟨q, free, cont⟩⟩ := next p hp
    · exact ⟨safe, Or.inl full⟩
    · exact ⟨safe, Or.inr ⟨q, free, cont n⟩⟩

theorem vacant_no_win : ¬ Win Vacant := by
  intro h
  exact singleton_no_win 0 (win_mono (fun _ h' => False.elim h') h)

end Cube5

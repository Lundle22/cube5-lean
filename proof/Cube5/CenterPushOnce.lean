import Cube5.CenterPushBurst

namespace Cube5.Threat
open Delay

variable {x o : Marks} {a b : Cell}

/-- The tactic only needs a quiet turn after a move outside the two ends. -/
def Unhurried (x o : Marks) (a b : Cell) : Prop :=
  ∀ p, Free x o p → p ≠ a → p ≠ b → Quiet (Put x p) (Put o a)

/-- A precomputed defense for just one end of O's threat suffices.
    If X takes the other end first, O may use any safe reply. -/
theorem one_sided (fa : Free x o a) (fb : Free x o b) (ne : a ≠ b)
    (line : Win (Put (Put o a) b)) (quick : Unhurried x o a b)
    (primary : Standing (Put x b) (Put o a))
    (fallback : ¬ Win (Put x a) ∧ Answer (Put x a) o) : Safe x o := by
  have clear : ¬ Win x := fun w => fallback.1 (win_mono (fun _ t => .inr t) w)
  refine Safe.of_step clear (.inr ?_)
  intro p fp
  by_cases pa : p = a
  · subst p
    exact fallback
  by_cases pb : p = b
  · subst p
    exact ⟨primary.step.1,.inr ⟨a,⟨fun t => t.elim ne fa.1,fa.2⟩,primary.safe⟩⟩
  have moved : Free (Put x b) (Put o a) p :=
    ⟨fun t => t.elim pb fp.1,fun t => t.elim pa fp.2⟩
  have delayed := (primary.step.2 p moved).answer
  rw [switch x] at delayed
  have ready : Burst.Press (Put x p) o a b :=
    ⟨⟨fun t => t.elim (Ne.symm pa) fa.1,fa.2⟩,
      ⟨fun t => t.elim (Ne.symm pb) fb.1,fun t => t.elim (Ne.symm ne) fb.2⟩,
      quick p fp pa pb⟩
  exact ⟨fun w => (primary.step.2 p moved).1
      (win_mono (fun _ t => t.imp_right Or.inr) w),
    Burst.press ready line delayed⟩

theorem both_sides (fa : Free x o a) (fb : Free x o b) (ne : a ≠ b)
    (line : Win (Put (Put o a) b))
    (primary : Standing (Put x b) (Put o a))
    (reverse : Standing (Put x a) (Put o b)) : Safe x o := by
  have ready : Ready x o [(a,b)] :=
    ⟨fa,fb,ne,line,by simp [Off],by simp [Off],trivial⟩
  exact safe ready ⟨reverse,primary⟩

end Cube5.Threat

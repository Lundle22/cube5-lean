import Cube5.Strategy

namespace Cube5

def One (p : Cell) := Put Vacant p

theorem one_no_win (p : Cell) : ¬ Win (One p) := by
  intro h
  exact singleton_no_win p (win_mono (fun _ h' => Or.resolve_right h' id) h)

def FirstCanForceAfter (p : Cell) : Prop :=
  Win (One p) ∨ ((∃ q, Free (One p) Vacant q) ∧
    ∀ q, Free (One p) Vacant q → ∃ n, Forces n (One p) (One q))

def SecondCanForceAfter (p : Cell) : Prop := ∃ n, Forces n Vacant (One p)

def DrawAt (p : Cell) : Prop := ¬ FirstCanForceAfter p ∧ ¬ SecondCanForceAfter p

/-- Extra friendly marks never hurt. The same defense, used by the player who
    opened, rules out an O win after any prescribed first move. -/
theorem first_nonloss (strategy : Safe Vacant Vacant) (p : Cell) :
    ¬ SecondCanForceAfter p :=
  safe_iff_no_force.mp (strategy.more_defense (c := One p) (fun _ h => False.elim h))

theorem every_opening_draws (strategy : Safe Vacant Vacant) (p : Cell) :
    DrawAt p := by
  refine ⟨?_, first_nonloss strategy p⟩
  rintro (w | ⟨⟨q, fq⟩, all⟩)
  · exact one_no_win p w
  obtain ⟨_, full | ⟨r, hr, cont⟩⟩ :=
    strategy.step vacant_no_win (p := p) ⟨id, id⟩
  · exact full q fq
  · exact safe_iff_no_force.mp cont (all r hr)

theorem strategy_of_replies
    (defense : ∀ p, ∃ q, Free (One p) Vacant q ∧ Safe (One p) (One q)) :
    Safe Vacant Vacant := by
  apply Safe.of_step vacant_no_win
  right
  exact fun p _ => ⟨one_no_win p, Or.inr (defense p)⟩

/-- Equivalence with the ordinary game. A missing defense for any opening
    yields a forced first-player win for that opening. -/
theorem strategy_iff_draws :
    Safe Vacant Vacant ↔ ∀ p, DrawAt p := by
  refine ⟨every_opening_draws, ?_⟩
  intro draw
  apply strategy_of_replies
  intro p
  apply Classical.byContradiction
  intro none
  apply (draw p).1
  right
  constructor
  · have move : ∃ q : Cell, q ≠ p := by
      by_cases hp : p = 0
      · exact ⟨1, by rw [hp]; decide⟩
      · exact ⟨0, Ne.symm hp⟩
    obtain ⟨q, hq⟩ := move
    exact ⟨q, fun h => h.elim hq id, id⟩
  · intro q fq
    apply Classical.byContradiction
    intro no
    exact none ⟨q, fq, safe_iff_no_force.mpr no⟩

def Reply (p : Cell) : Cell := if p = 62 then 0 else 62

theorem reply_legal (p : Cell) : Free (One p) Vacant (Reply p) := by
  simp [Free, One, Put, Vacant, Reply]
  split
  · rename_i hp; rw [hp]; decide
  · rename_i hp; exact Ne.symm hp

/-- These are the two obligations corresponding to the computational drivers. -/
def CenterDefense : Prop := Safe (One 62) (One 0)

def OutsideDefense : Prop :=
  ∀ p : Cell, p ≠ 62 → Safe (One p) (One 62)

theorem safe_of_branches (center : CenterDefense) (outside : OutsideDefense) :
    Safe Vacant Vacant := by
  apply strategy_of_replies
  intro p
  refine ⟨Reply p, reply_legal p, ?_⟩
  by_cases hp : p = 62
  · subst p
    exact center
  · simpa [Reply, hp] using outside p hp

theorem draw_of_branches (center : CenterDefense) (outside : OutsideDefense) :
    ∀ p, DrawAt p := every_opening_draws (safe_of_branches center outside)

end Cube5

import Cube5.Delay
import Cube5.Opening

namespace Cube5.Delay

/-- Recover a previous X board from the final set and the last move.
    A list entry can come first or last in the serialized board. -/
def remove (endBoard : Marks) (p : Cell) : Marks := fun x => x ≠ p ∧ endBoard x

theorem remove_put {a : Marks} {p : Cell} (hp : ¬ a p) :
    remove (Put a p) p = a := by
  funext i
  apply propext
  constructor
  · exact fun h => h.2.resolve_left h.1
  · exact fun h => ⟨fun eq => hp (eq ▸ h), Or.inr h⟩

theorem remove_on {xs : List Cell} (nd : xs.Nodup) (p : Cell) :
    remove (On xs) p = On (xs.erase p) := by
  funext i
  exact propext nd.mem_erase_iff.symm

/-- When one exceptional child is possible, any change to O's move must
    solve the entire parent. A sole-gap parent already has a fixed block.
    In that case it suffices to solve the actual child with the block. -/
theorem predecessor {order : Order} {a start actual : Marks} {t : List Cell} {h : Cell}
    (exception : Marks → Prop)
    (clear : ¬ Win a) (pre : Prefix order a start t)
    (pos : Position a start t actual) (move : Ordinary order a start t h)
    (normal : ∀ p, Free a (Put (Board start t) h) p →
      ¬ exception (Put a p) → Answer (Put a p) (Put (Board start t) h))
    (intervene : ∀ x, exception x → ∀ p, x p →
      Free (remove x p) (Put (Board start t) h) p →
      Prefix order (remove x p) start t →
      ((∀ i, ¬ Gap (remove x p) (Board start t) i) →
        First (remove x p) (Board start t) (order t) h →
        Answer (remove x p) (Board start t)) ∧
      (SoleGap (remove x p) (Board start t) h →
        Answer x (Put (Board start t) h))) :
    Answer a actual := by
  have back (p : Cell) (legal : Free a (Put (Board start t) h) p)
      (bad : exception (Put a p)) := by
    have r := intervene (Put a p) bad p (Or.inl rfl)
    rw [remove_put legal.1] at r
    exact r legal pre
  have continueIf (ok : ∀ p, Free a (Put (Board start t) h) p →
      Answer (Put a p) (Put (Board start t) h)) : Answer a actual := by
    obtain ⟨q, legal, same⟩ := move.reply pre pos
    refine Or.inr ⟨q, legal, ?_⟩
    rw [same]
    exact Safe.of_step clear (.inr (fun p hp => ⟨move.no_win hp, ok p hp⟩))
  cases move with
  | prefer quiet choice =>
    by_cases hit : ∃ p, Free a (Put (Board start t) h) p ∧ exception (Put a p)
    · obtain ⟨p, legal, bad⟩ := hit
      rw [pos.of_quiet quiet]
      exact (back p legal bad).1 quiet choice
    · exact continueIf (fun p hp => normal p hp (fun bad => hit ⟨p, hp, bad⟩))
  | block sole =>
    apply continueIf
    intro p hp
    by_cases bad : exception (Put a p)
    · exact (back p hp bad).2 sole
    · exact normal p hp bad

end Cube5.Delay

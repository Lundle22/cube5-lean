import Cube5.QuadRest
import Cube5.NetworkProof

namespace Cube5.QuadMask
open Delay

/-- The verified reply library handles every X7 ordering when a test
    succeeds for any ordering of its four variable cells. -/
def Equipped (a : Marks) :=
  (∃ ds, On (ds ++ base) = a ∧ Network.Covers Network.allPlans ds) ∨
  ∃ p q r u : Cell, On (u :: r :: q :: p :: base) = a ∧ Spare data p q r u

theorem equip {a : Marks} (yes : Equipped a) : Answer a (On after) := by
  rcases yes with ⟨ds,rfl,use⟩ | ⟨p,q,r,u,rfl,use⟩
  · exact Network.provide Network.allValid use
  · exact serve valid use

def Hole (a : Marks) :=
  ∃ u, Free a (On after) u ∧ ¬ Equipped (Put a u)

theorem complete {a : Marks} (calm : Quiet a (On before))
    (free : Free a (On before) 112) (ok : ¬ Hole a) :
    Answer a (On before) := by
  refine .inr ⟨112,free,?_⟩
  rw [put_on]
  refine Safe.of_step (fun w => calm 112 free (win_mono (fun _ h => .inr h) w)) (.inr ?_)
  intro u hu
  have prior : Free a (On before) u :=
    ⟨hu.1,fun m => hu.2 (List.mem_cons_of_mem _ m)⟩
  exact ⟨calm _ prior,equip (Classical.byContradiction (fun no => ok ⟨u,hu,no⟩))⟩

def Pending : Prop :=
  ∀ q ∈ CenterTriangle.Sharp.Seat.choices, ∀ xs : List Cell, xs.length = 3 → (xs ++ base).Nodup →
    (∀ i ∈ xs ++ base, i ∉ q :: CenterTriangle.Sharp.Seat.before) →
    CenterTriangle.Sharp.Seat.cover q xs →
    Quiet (On (xs ++ base)) (On (q :: CenterTriangle.Sharp.Seat.before)) →
    q ≠ 20 → (q = 83 → 112 ∉ xs) → (q = 41 → 112 ∈ xs → 124 ∉ xs) →
    (q = 41 → ¬ Finished (On (xs ++ base))) →
    (q = 41 → 112 ∉ xs → ¬ Match xs) →
    (q = 41 → 112 ∉ xs → Hole (On (xs ++ base))) →
    Answer (On (xs ++ base)) (On (q :: CenterTriangle.Sharp.Seat.before))

theorem remaining (p : Pending) : EAttack.Rest := by
  apply reduce
  intro q ok xs n nd apart inc calm skip a b miss pair
  have fallback := p _ ok xs n nd apart inc calm skip a b miss pair
  by_cases h : q = 41 ∧ 112 ∉ xs ∧ ¬ Hole (On (xs ++ base))
  · obtain ⟨rfl,fresh,all⟩ := h
    exact complete calm ⟨fun used => (List.mem_append.mp used).elim fresh (by decide),
      by unfold On before; decide⟩ all
  apply fallback
  exact fun e free => Classical.byContradiction (fun no => h ⟨e,free,no⟩)

end Cube5.QuadMask
#print axioms Cube5.QuadMask.remaining

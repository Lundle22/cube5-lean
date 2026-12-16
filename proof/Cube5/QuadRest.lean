import Cube5.QuadChecked
import Cube5.EAttackRestCore

namespace Cube5.QuadMask
open Delay

/-- This test asks for all replies against the same O6. Different possible
    X7 marks can be defended by different members of the catalog. -/
def Match (xs : List Cell) : Prop :=
  ∃ p q r : Cell, On (r :: q :: p :: base) = On (xs ++ base) ∧
    rows p q r data ||| lineMask (r :: q :: p :: base) ||| lineMask after = 2^125-1

theorem play {xs : List Cell} (_n : xs.length = 3) (out : 112 ∉ xs)
    (ok : Match xs) : Answer (On (xs ++ base)) (On before) := by
  obtain ⟨p,q,r,align,mask⟩ := ok
  have room : ∃ w : Cell, w ∉ r :: q :: p :: base ∧ w ∉ after := by
    apply Classical.byContradiction
    intro bad
    have sub : List.finRange 125 ⊆ (r :: q :: p :: base) ++ after := by
      intro i _
      by_cases hit : i ∈ r :: q :: p :: base
      · exact List.mem_append_left after hit
      exact List.mem_append_right _ (Classical.byContradiction (fun e => bad ⟨i,hit,e⟩))
    have imp := cover_length (l := List.finRange 125) (by decide +kernel) sub
    simp [base,after,before] at imp
  have ans := solve valid p q r mask room
  rw [align] at ans
  exact Packed.intervention 112 ⟨fun h => (List.mem_append.mp h).elim out (by decide),by decide⟩ ans

def Open : Prop :=
  ∀ q ∈ CenterTriangle.Sharp.Seat.choices, ∀ xs : List Cell, xs.length = 3 → (xs ++ base).Nodup →
    (∀ i ∈ xs ++ base, i ∉ q :: CenterTriangle.Sharp.Seat.before) →
    CenterTriangle.Sharp.Seat.cover q xs →
    Quiet (On (xs ++ base)) (On (q :: CenterTriangle.Sharp.Seat.before)) →
    q ≠ 20 → (q = 83 → 112 ∉ xs) → (q = 41 → 112 ∈ xs → 124 ∉ xs) →
    (q = 41 → ¬ Finished (On (xs ++ base))) →
    (q = 41 → 112 ∉ xs → ¬ Match xs) →
    Answer (On (xs ++ base)) (On (q :: CenterTriangle.Sharp.Seat.before))

theorem reduce (plan : Open) : EAttack.Rest := by
  intro q ok xs n nd apart inc calm skip a b
  by_cases eq : q = 41
  · subst q
    by_cases done : Finished (On (xs ++ base))
    · exact answered done
    by_cases out : 112 ∉ xs
    · by_cases yes : Match xs
      · exact play n out yes
      exact plan _ ok xs n nd apart inc calm skip a b (fun _ => done) (fun _ _ => yes)
    exact plan _ ok xs n nd apart inc calm skip a b (fun _ => done) (fun _ h => False.elim (out h))
  exact plan _ ok xs n nd apart inc calm skip a b (fun h => False.elim (eq h)) (fun h => False.elim (eq h))

end Cube5.QuadMask
#print axioms Cube5.QuadMask.reduce

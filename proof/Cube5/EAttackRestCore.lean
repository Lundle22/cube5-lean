import Cube5.SharpSeat

namespace Cube5.EAttack
open CenterTriangle.Sharp.Seat Delay

/-- The quiet sixth moves outside the three special responses. -/
def Rest : Prop :=
  ∀ q ∈ choices, ∀ xs : List Cell, xs.length = 3 → (xs ++ base).Nodup →
    (∀ i ∈ xs ++ base, i ∉ q :: before) → cover q xs →
    Quiet (On (xs ++ base)) (On (q :: before)) →
    q ≠ 20 → (q = 83 → 112 ∉ xs) → (q = 41 → 112 ∈ xs → 124 ∉ xs) →
    Answer (On (xs ++ base)) (On (q :: before))

end Cube5.EAttack

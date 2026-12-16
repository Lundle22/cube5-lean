import Cube5.Delay
import Cube5.Opening

namespace Cube5.MixedOpen

abbrev denied : List Cell := [124,93,31,0,62,33]
abbrev danger : List Cell := [3,63,123]

/-- The only line through 33 and one of the fixed X marks is
    [3,33,63,93,123]. Avoid a pair that would give X a four on it. -/
def Eligible (p q : Cell) : Prop :=
  p ∉ denied ∧ q ∉ denied ∧ q ≠ p ∧ (p ∈ danger → q ∉ danger)

instance (p q : Cell) : Decidable (Eligible p q) := by
  unfold Eligible
  infer_instance

def Grid (pairs : Cell → Cell → Prop) : Prop :=
  ∀ p q, Eligible p q → pairs p q → ∀ r, r ∉ denied → r ≠ p → r ≠ q →
    Delay.Answer (On [124,93,p,q,r]) (On [33,31,0,62])

end Cube5.MixedOpen


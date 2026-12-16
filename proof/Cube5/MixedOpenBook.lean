import Cube5.MixedOpenGrid
import Cube5.TriBook

namespace Cube5.MixedOpen

/-- A mask has to cover the whole legal third-coordinate row to give a
    defense for a selected pair. -/
theorem of_book {pairs : Cell → Cell → Prop} {m : Nat}
    (hit : ∀ p q, Eligible p q → pairs p q → ∀ r, r ∉ denied → r ≠ p → r ≠ q →
      m.testBit (TriGrid.index p q r) = true)
    (book : TriGrid.Book [124,93] [33,31,0,62] m) : Grid pairs := by
  intro p q ok picked r fresh rp rq
  obtain ⟨z,left,right,safe⟩ := book p q r (hit p q ok picked r fresh rp rq)
  have perm : On [124,93,p,q,r] = On [r,q,p,124,93] := by
    funext i
    simp [On,or_comm,or_assoc,or_left_comm]
  rw [perm]
  refine Or.inr ⟨z,⟨left,right⟩,?_⟩
  rw [put_on]
  exact safe

end Cube5.MixedOpen


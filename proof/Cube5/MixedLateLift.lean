import Cube5.MixedLate
namespace Cube5.FamilyLate.MixedLate
open Packed

/-- A single concrete three-move continuation works for all six orders. -/
theorem singletonMoves {xs ys : List Cell} (a b c z : Cell)
    (fresh : z ∉ c :: b :: a :: xs) (avail : z ∉ ys)
    (future : Safe (On (c :: b :: a :: xs)) (On (z :: ys))) :
    Triple xs ys [[a],[b],[c]] := by
  intro p q r choices
  obtain ⟨hp, hq, hr, split⟩ := choices
  have ha := split [a] (by simp)
  have hb := split [b] (by simp)
  have hc := split [c] (by simp)
  clear split
  simp at hp hq hr ha hb hc
  have eq : On (r :: q :: p :: xs) = On (c :: b :: a :: xs) := by
    funext i
    apply propext
    simp only [On,List.mem_cons]
    grind
  refine ⟨z, ?_, avail, ?_⟩
  · change ¬ On (r :: q :: p :: xs) z
    rw [eq]
    exact fresh
  rw [eq]
  exact future

end Cube5.FamilyLate.MixedLate


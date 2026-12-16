import Cube5.FamilyLateLeaf
import Cube5.Branches

namespace Cube5.MixedOther
open Packed FamilyLate

/-- Reserve two singleton pools for the two known X cells.
    The next attack may use any other pool. -/
theorem spread {xs ys : List Cell} {p q : Cell} {bags : List (List Cell)}
    (plan : Triple xs ys ([p] :: [q] :: bags))
    (sep : p ≠ q ∧ p ∉ bags.flatten ∧ q ∉ bags.flatten) :
    Branches (q :: p :: xs) ys (lineMask bags.flatten) := by
  intro x hx
  have mem := (lineMask_spec _ _).mp hx
  have px : p ≠ x := fun eq => sep.2.1 (eq.symm ▸ mem)
  have qx : q ≠ x := fun eq => sep.2.2 (eq.symm ▸ mem)
  apply plan p q x
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [mem]
  intro b hb
  simp only [List.mem_cons] at hb
  rcases hb with rfl | rfl | hb
  · simp [Ne.symm sep.1, Ne.symm px]
  · simp [sep.1, Ne.symm qx]
  · exact ⟨fun hp => False.elim (sep.2.1 (List.mem_flatten.mpr ⟨b,hb,hp⟩)),
      fun hq => False.elim (sep.2.2 (List.mem_flatten.mpr ⟨b,hb,hq⟩))⟩

end Cube5.MixedOther

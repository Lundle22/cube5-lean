import Cube5.NetStampTripleFall

namespace Cube5.NetStamp.Triple
open Book

theorem doneMap {xs ys : List Cell} {x t : Cell} (moves : List CubeMove)
    (fixed : (∀ i : Cell, act moves i ∈ xs ↔ i ∈ xs) ∧ (∀ i : Cell, act moves i ∈ ys ↔ i ∈ ys))
    (hx : act moves x = t) (ok : Done xs ys t) : Done xs ys x := by
  subst t
  intro y free
  obtain ⟨g,iso⟩ := reversible moves
  have eq (i j : Cell) : act moves i = act moves j ↔ i = j :=
    ⟨fun e => by simpa only [iso.left] using congrArg g e,congrArg _⟩
  have fx : Free (On (act moves x :: xs)) (On ys) (act moves y) := by
    simpa only [Free,On,List.mem_cons,eq,fixed.1,fixed.2] using free
  have s := (ok _ fx).relabel iso
  have left : On (act moves y :: act moves x :: xs) ∘ act moves = On (y :: x :: xs) := by
    funext i
    apply propext
    simp only [Function.comp_apply,On,List.mem_cons,eq,fixed.1]
  have right : On ys ∘ act moves = On ys := funext fun i => propext (fixed.2 i)
  rwa [left,right] at s

end Cube5.NetStamp.Triple

import Cube5.NetStampProject

namespace Cube5.NetStamp.Project
open Network Packed QuadMask Delay Rows Book Triple

variable {xs ys ds ts : List Cell} {m n : Nat}

theorem transport (moves : List CubeMove) (strips : List Strip)
    (ok : Works (act moves) strips)
    (fixed : (∀ i : Cell, act moves i ∈ xs ↔ i ∈ xs) ∧ (∀ i : Cell, act moves i ∈ ys ↔ i ∈ ys))
    (hx : ds.map (act moves) = ts)
    (report : Double.Report (ts ++ xs) ys m) (n : Nat) (sub : send strips n &&& m = send strips n) :
    Double.Report (ds ++ xs) ys n := by
  intro r u h
  have hit := sent ok h
  rw [← sub,Nat.testBit_and,Bool.and_eq_true] at hit
  have ans := report _ _ hit.2
  obtain ⟨g,iso⟩ := reversible moves
  apply mapAnswer iso.symm
  have swap (i j : Cell) : g i = j ↔ i = act moves j := by
    constructor
    · intro e; rw [← e,iso.right]
    · intro e; rw [e,iso.left]
  have base (l : List Cell) (eq : ∀ i, act moves i ∈ l ↔ i ∈ l) (i : Cell) :
      g i ∈ l ↔ i ∈ l := by rw [← eq (g i),iso.right]
  have first (i : Cell) : g i ∈ ds ↔ i ∈ ts :=
    Iff.of_eq (congrFun ((on_map iso ds).trans (congrArg On hx)) i)
  have eq : On (u :: r :: (ds ++ xs)) ∘ g =
      On (act moves u :: act moves r :: (ts ++ xs)) := by
    funext i; apply propext
    simp only [On,Function.comp_apply,List.mem_cons,List.mem_append,swap,first,base xs fixed.1]
  have rest : On ys ∘ g = On ys := funext (fun i => propext (base ys fixed.2 i))
  rwa [eq,rest]

end Cube5.NetStamp.Project
#print axioms Cube5.NetStamp.Project.transport

import Cube5.FamilySideRows
import Cube5.AxisNextOutside

namespace Cube5.FamilySide

open AxisNext Outside Enter

/-- Three orientations of the earliest possible quiet X4 set. -/
def checked (xs : List Cell) : Prop :=
  xs ⊆ [1,2,3,93] ∨ xs ⊆ [5,10,15,93] ∨ xs ⊆ [25,50,75,93]

private theorem pull {f : Cell → Cell} (iso : LineAutomorphism f f)
    {x y : List Cell} (hx : ∀ p ∈ y, f p ∈ x)
    (fb : ∀ p ∈ [31,124,0,62], f p = p)
    (ok : Safe (On x) (On [31,124,0,62])) :
    Safe (On y) (On [31,124,0,62]) := by
  have same : On [31,124,0,62] ∘ f = On [31,124,0,62] := by
    funext p
    apply propext
    change f p ∈ [31,124,0,62] ↔ p ∈ [31,124,0,62]
    constructor
    · intro h
      have e := fb _ h
      rw [iso.left] at e
      rwa [e]
    · intro h
      rwa [fb _ h]
  have back := ok.relabel iso
  rw [same] at back
  exact back.less_attack hx

theorem solved {xs : List Cell} (done : checked xs) : Safe (On xs) full := by
  unfold full base
  rw [put_on]
  have rowY : Safe (On [5,10,15,93]) (On [31,124,0,62]) :=
    pull CubeMove.swapXY.symmetry (by decide +kernel) (by decide +kernel) firstOne
  have rowZ : Safe (On [25,50,75,93]) (On [31,124,0,62]) :=
    pull CubeMove.swapYZ.symmetry (by decide +kernel) (by decide +kernel) rowY
  rcases done with x | y | z
  · exact firstOne.less_attack (fun _ h => x h)
  · exact rowY.less_attack (fun _ h => y h)
  · exact rowZ.less_attack (fun _ h => z h)

/-- Only the unhandled quiet boards need to be supplied by later proofs. -/
theorem finishOne (rest : ∀ xs : List Cell, xs.length = 4 → xs.Nodup → [93] ⊆ xs →
    (∀ i ∈ xs, ¬ full i) → Quiet (On xs) full → ¬ checked xs → Safe (On xs) full) :
    QuietStart [93] full := by
  intro xs size nd has apart calm
  by_cases done : checked xs
  · exact solved done
  · exact rest xs size nd has apart calm done

end Cube5.FamilySide

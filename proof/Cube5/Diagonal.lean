import Cube5.Opening
import Cube5.Symmetry

namespace Cube5

def OutsideAligned : Prop :=
  ∀ p x : Cell, x ≠ p → p ∉ [0,31,62,93,124] → x ∉ [0,31,62,93,124] →
    Safe (On [x,p]) (On [0,62])

private abbrev mainDiagonal : List Cell := [0,31,62,93,124]

-- The three diagonals are the preimages of the main diagonal under the
-- identity and the two reflections. A noncenter cell misses at least two.
private theorem two_clear (p : Cell) (ne : p ≠ 62) :
    (p ∉ mainDiagonal ∧ CubeMove.flipX.act p ∉ mainDiagonal) ∨
    (p ∉ mainDiagonal ∧ CubeMove.flipY.act p ∉ mainDiagonal) ∨
    (CubeMove.flipX.act p ∉ mainDiagonal ∧ CubeMove.flipY.act p ∉ mainDiagonal) := by
  have all : ∀ i ∈ List.finRange 125, i ≠ 62 →
      (i ∉ mainDiagonal ∧ CubeMove.flipX.act i ∉ mainDiagonal) ∨
      (i ∉ mainDiagonal ∧ CubeMove.flipY.act i ∉ mainDiagonal) ∨
      (CubeMove.flipX.act i ∉ mainDiagonal ∧ CubeMove.flipY.act i ∉ mainDiagonal) := by
    decide +kernel
  exact all p (in_board p) ne

private theorem common_clear {a b c d e f : Prop}
    (left : a ∧ b ∨ a ∧ c ∨ b ∧ c) (right : d ∧ e ∨ d ∧ f ∨ e ∧ f) :
    a ∧ d ∨ b ∧ e ∨ c ∧ f := by
  rcases left with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases right with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all

private theorem aligned_reply (h : OutsideAligned) {p x : Cell} (ne : x ≠ p)
    {f : Cell → Cell} (u : LineAutomorphism f f) (fixed : f 62 = 62)
    (hp : f p ∉ mainDiagonal) (hx : f x ∉ mainDiagonal) :
    ∃ q, q ∉ [x,p] ∧ q ∉ [62] ∧ Safe (On [x,p]) (On [q,62]) := by
  have inj (i j : Cell) : f i = f j ↔ i = j :=
    ⟨fun e => by simpa only [u.left] using congrArg f e, congrArg f⟩
  have free (i : Cell) (hi : f i ∉ mainDiagonal) : f 0 ≠ i := by
    intro e
    apply hi
    rw [← e, u.left]
    decide
  refine ⟨f 0, by simp [free x hx, free p hp], ?_, ?_⟩
  · rw [← fixed]
    simp [inj]
  · have pull (i j : Cell) : On [f i,f j] ∘ f = On [i,j] := by
      funext t
      simp [On, inj]
    have safe := (h (f p) (f x) (fun e => ne ((inj x p).mp e)) hp hx).relabel u
    rw [pull, ← u.left 0, ← fixed, pull] at safe
    exact safe

/-- O plays the center first. Only after seeing both X marks does O
    choose a diagonal avoiding both and take the corresponding corner. -/
theorem outside_of_aligned (h : OutsideAligned) : OutsideDefense := by
  intro p hp
  rw [one_on, one_on]
  apply short_step (by simp)
  intro x hx ox
  have ne : x ≠ p := by simpa using hx
  have outside : x ≠ 62 := by simpa using ox
  rcases common_clear (two_clear p hp) (two_clear x outside) with a | b | c
  · exact aligned_reply h ne LineAutomorphism.identity rfl a.1 a.2
  · exact aligned_reply h ne CubeMove.flipX.symmetry CubeMove.flipX.center b.1 b.2
  · exact aligned_reply h ne CubeMove.flipY.symmetry CubeMove.flipY.center c.1 c.2

end Cube5

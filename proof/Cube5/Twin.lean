import Cube5.Five

namespace Cube5.Twin

def fixed : List Cell := [62,64,72]

def Defend (a b : Marks) : Prop := ∃ q, Free a b q ∧ Safe a (Put b q)

def reflect : Cell → Cell := CubeMove.inner.act ∘ CubeMove.flipZ.act

noncomputable def moves : List (Cell → Cell) :=
  [id, CubeMove.swapXY.act, reflect, CubeMove.swapXY.act ∘ reflect]

def Stable (f : Cell → Cell) : Prop :=
  (∃ g, LineAutomorphism f g) ∧ MainFour ∘ f = MainFour ∧ On fixed ∘ f = On fixed

theorem stable {f : Cell → Cell} (m : f ∈ moves) : Stable f := by
  have prod := CubeMove.inner.symmetry.comp CubeMove.flipZ.symmetry
  have sym : ∃ g, LineAutomorphism f g := by
    simp only [moves, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact ⟨_, LineAutomorphism.identity⟩
    · exact ⟨_, CubeMove.swapXY.symmetry⟩
    · exact ⟨_, prod⟩
    · exact ⟨_, CubeMove.swapXY.symmetry.comp prod⟩
  have good : ∀ r ∈ moves, ∀ i ∈ List.finRange 125,
      (MainFour (r i) ↔ MainFour i) ∧ (On fixed (r i) ↔ On fixed i) := by
    unfold MainFour On
    decide +kernel
  exact ⟨sym, funext fun i => propext (good _ m i (in_board i)).1,
    funext fun i => propext (good _ m i (in_board i)).2⟩

theorem transfer {a b : Marks} {f g : Cell → Cell} (iso : LineAutomorphism f g)
    (d : Defend a b) : Defend (a ∘ f) (b ∘ f) := by
  obtain ⟨q, fresh, safe⟩ := d
  refine ⟨g q, ?_, ?_⟩
  · change Free a b (f (g q))
    rwa [iso.right]
  · rw [iso.put, iso.right]
    exact safe.relabel iso

def rows : List (Cell × List Cell) := [
  (12, [37,87,112]),
  (37, [12,87,112]),
  (87, [12,37,112]),
  (14, [39,89,114]),
  (39, [14,89,114]),
  (89, [14,39,114]),
  (52, [57,67]),
  (57, [52,67]),
  (2, [32,92,122]),
  (32, [2,92,122]),
  (82, [22,42,102]),
  (14, [38,86,110]),
  (54, [59,69,74]),
  (59, [54,69,74]),
  (74, [54,59,69]),
  (4, [34,94,124]),
  (34, [4,94,124]),
  (84, [24,44,104]),
  (24, [44,84,104]),
  (50, [56,68,74]),
  (56, [50,68,74]),
  (74, [50,56,68]),
  (54, [58,66,70]),
  (58, [54,66,70])]

def extra (l : List Cell) (h : Cell) := l.filter fun i => i != h && !(fixed.contains i)

def Fits (l : List Cell) (h : Cell) : Prop :=
  let xs := extra l h
  3 < xs.length ∨ ∃ f ∈ moves, ∃ r ∈ rows, f h = r.1 ∧
    xs.length = r.2.length ∧ (∀ i ∈ xs, f i ∈ r.2) ∧ ∀ j ∈ r.2, j ∈ xs.map f

noncomputable instance (l : List Cell) (h : Cell) : Decidable (Fits l h) := by
  unfold Fits
  infer_instance

set_option maxHeartbeats 5000000 in
theorem routing : ∀ l ∈ lines, (∀ i ∈ l, ¬ MainFour i) →
    ∀ h ∈ l, h ∉ fixed → Fits l h := by
  unfold MainFour On
  decide +kernel

end Cube5.Twin


import Cube5.Hinge

namespace Cube5.Hinge

private theorem holes : ∀ l ∈ lines, (52 ∈ l ∧ 67 ∈ l) ∨
    ∃ u ∈ l, ∃ v ∈ l, ∃ w ∈ l,
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬ core u ∧ ¬ core v ∧ ¬ core w := by
  unfold core On
  decide +kernel

theorem calm {z : Cell} (ok : z ∈ options) : Quiet (Put core z) MainFour := by
  intro p _
  rintro ⟨l, hl, full⟩
  have two (i : Cell) (hi : i ∈ l) (notX : ¬ core i) : i = p ∨ i = z :=
    (full i hi).imp_right (fun h => h.resolve_right notX)
  rcases holes l hl with special | ⟨a,ha,b,hb,c,hc,ab,ac,bc,na,nb,nc⟩
  · have fresh : z ≠ 52 ∧ z ≠ 67 := by
      constructor <;> rintro rfl <;> exact absurd ok (by decide +kernel)
    have one := (two 52 special.1 (by unfold core On; decide)).resolve_right (Ne.symm fresh.1)
    have other := (two 67 special.2 (by unfold core On; decide)).resolve_right (Ne.symm fresh.2)
    exact (by decide : (52 : Cell) ≠ 67) (one.trans other.symm)
  rcases two a ha na with h | h <;> rcases two b hb nb with j | j <;>
    rcases two c hc nc with k | k <;>
    first | exact ab (h.trans j.symm) | exact ac (h.trans k.symm) | exact bc (j.trans k.symm)


/-- Only when X already has 57 does the quiet strategy have to stay off
    the remaining two cells of the line through 57, 62 and 72. -/
def Careful : Prop :=
  ∀ xs, CenterSet MainFour xs → 64 ∈ xs → 72 ∈ xs →
    xs.length = 5 → Quiet (On xs) MainFour →
    ∃ v, (57 ∈ xs → v ≠ 52 ∧ v ≠ 67) ∧
      Free (On xs) MainFour v ∧ Safe (On xs) (Put MainFour v)

theorem quiet_of_careful (policy : Careful) : TwinQuiet := by
  intro xs s a b size quiet
  obtain ⟨v, _, next⟩ := policy xs s a b size quiet
  exact ⟨v,next⟩

theorem plan_of_careful (policy : Careful) : Plan := by
  intro z ok
  have shape : ∀ y ∈ options, (y :: [62,64,72,57] : List Cell).Nodup ∧
      (∀ i ∈ (y :: [62,64,72,57] : List Cell), ¬ MainFour i) ∧
      Free (Put core y) MainFour 52 := by
    unfold Free Put core MainFour On
    decide +kernel
  obtain ⟨nd,sep,space⟩ := shape z ok
  have clear : ¬ Win (Put core z) := fun w =>
    calm ok 52 space (win_mono (fun _ old => .inr old) w)
  have quiet := calm ok
  unfold core at clear quiet ⊢
  rw [put_on] at clear quiet ⊢
  obtain ⟨v, avoid, after⟩ := policy [z,62,64,72,57] ⟨nd, by simp, sep, clear⟩
    (by simp) (by simp) rfl quiet
  have restrict := avoid (by simp)
  exact ⟨v, restrict.1, restrict.2, after⟩

end Cube5.Hinge

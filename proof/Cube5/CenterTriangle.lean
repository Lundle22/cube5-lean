import Cube5.CenterTrianglePlay
import Cube5.CenterTriangleRoute
import Cube5.CenterTriangleColor

namespace Cube5.CenterTriangle
open Orbit

abbrev sample := Exchange.Sample [62] goal 4 pick
abbrev NormalPlan := Backup (Put (On [104,24,0]) 33) 91 [62]
abbrev OtherPlan := Backup (Put (On [91,33,0]) 24) 104 [62,31]

private theorem normal (main : Main) (plan : NormalPlan) : Three 24 104 33 91 := by
  have route : Route (Put (On [104,24,0]) 33) 91 [62] := by
    refine ⟨?_,by unfold Put On; decide,by decide,plan⟩
    have eq : ∀ i : Cell, Put (Put (On [104,24,0]) 33) 91 i ↔ goal i := by
      unfold goal Put On
      decide +kernel
    exact funext fun i => propext (eq i)
  have left := route.continueWith main
  have right : Continue (Put (On [104,24,0]) 91) [62] := by
    refine left.map CubeMove.inner.symmetry ?_ (by decide +kernel) (by decide +kernel)
    have eq : ∀ i : Cell, Put (On [104,24,0]) 33 (CubeMove.inner.act i) ↔
        Put (On [104,24,0]) 91 i := by
      unfold Put On
      decide +kernel
    exact funext fun i => propext (eq i)
  intro x y nd hx hy
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hx hy
  refine three left right (by decide) (by unfold On; decide) (by unfold On; decide)
    (by unfold Geometry On; decide +kernel)
    ⟨nd,by simp,?_,on_short (by simp)⟩ rfl (by simp) ?_ ?_
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    · simp [On,hy]
    · simp [On,hx]
    · unfold On; decide
  · simp [Ne.symm hy.2.2.2.1,Ne.symm hx.2.2.2.1]
  · simp [Ne.symm hy.2.2.2.2,Ne.symm hx.2.2.2.2]

private theorem exceptionalCase (main : Main) (plan : OtherPlan) : ExceptionPlan := by
  have route : Route (Put (On [91,33,0]) 24) 104 [62,31] := by
    refine ⟨?_,by unfold Put On; decide,by decide,plan⟩
    have eq : ∀ i : Cell, Put (Put (On [91,33,0]) 24) 104 i ↔ goal i := by
      unfold goal Put On
      decide +kernel
    exact funext fun i => propext (eq i)
  have left := route.continueWith main
  have right : Continue (Put (On [91,33,0]) 104) [62,31] := by
    refine left.map CubeMove.swapYZ.symmetry ?_ (by decide +kernel) (by decide +kernel)
    have eq : ∀ i : Cell, Put (On [91,33,0]) 24 (CubeMove.swapYZ.act i) ↔
        Put (On [91,33,0]) 104 i := by
      unfold Put On
      decide +kernel
    exact funext fun i => propext (eq i)
  intro y nd hy
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hy
  refine three left right (by decide) (by unfold On; decide) (by unfold On; decide)
    (by unfold Geometry On; decide +kernel)
    ⟨nd,by simp,?_,on_short (by simp)⟩ rfl (by simp) ?_ ?_
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    · simp [On,hy]
    · unfold On; decide
    · unfold On; decide
  · simp [Ne.symm hy.2.2.2.1]
  · simp [Ne.symm hy.2.2.2.2]

/-- A single symmetric target, plus two four-mark defenses when X occupies
    a target cell, suffices for every opening with X at the center. -/
theorem center_of_representatives (main : Reduced sample goal)
    (normalPlan : NormalPlan) (extraPlan : OtherPlan) : CenterDefense := by
  have full : Main := by
    intro xs s size calm
    refine Exchange.cover (by decide) design main ⟨size,s.distinct,?_,s.apart,calm⟩ s.clear
    simpa using s.center
  exact center (normal full normalPlan) (exceptionalCase full extraPlan)

end Cube5.CenterTriangle

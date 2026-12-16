import Cube5.SharpLate

namespace Cube5.CenterTriangle.Sharp
open Delay Orbit AxisNext Book

def starts : List Cell := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,32,35,36,37,38,40,41,42,43,50,51,52,53,54,55,56,57,58,60,61,63,65,66,67,68,75,76,77,78,79,80,81,82,83,85,86,87,88,90,92,93,100,101,102,103,124]
abbrev Anchor := ∀ y ∈ starts, Safe (On [104,y,31,62]) defense
abbrev swap := CubeMove.swapYZ.act
abbrev turn := act [.layers,.inner,.layers]

set_option maxHeartbeats 1500000 in
private theorem table : ∀ y : Cell, y ∈ starts →
    [104,y,31,62].Nodup ∧ y ∉ [0,33,91,24,104] ∧ swap y ∈ starts := by
  decide +kernel

private theorem lineUp (main : Main) (first : Anchor) (last : Late)
    {y : Cell} (ok : y ∈ starts) : Continue defense [y,31,62] := by
  refine Strategy.toContinue (t := 104)
    ⟨?_,by unfold defense Put On; decide,(table y ok).1,rfl,first y ok,?_⟩ main
  · have eq : ∀ i : Cell, Put defense 104 i ↔ goal i := by
      unfold defense goal Put On
      decide +kernel
    exact funext fun i => propext (eq i)
  · intro xs s n held h g free
    exact lateAnswer last s n (held (by simp)) g free

private theorem selected (main : Main) (first : Anchor) (last : Late)
    {y : Cell} (ok : y ∈ starts) : Safe (On [y,31,62]) (On [91,33,0]) := by
  obtain ⟨nd,hy,both⟩ := table _ ok
  have left := lineUp main first last ok
  have right : Continue (Put (On [91,33,0]) 104) [y,31,62] := by
    refine image (lineUp main first last both) CubeMove.swapYZ.symmetry ?_ rfl
      (by decide +kernel)
    have eq : ∀ i : Cell, defense (CubeMove.swapYZ.act i) ↔
        Put (On [91,33,0]) 104 i := by
      unfold defense Put On
      decide +kernel
    exact funext fun i => propext (eq i)
  have geom : Geometry (On [91,33,0]) [62,31] 24 104 := by
    unfold Geometry On
    decide +kernel
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hy
  refine three left right (by decide) (by unfold On; decide) (by unfold On; decide)
    (fun l hl inc => geom l hl (fun i hi => inc i (List.mem_cons_of_mem y (by simpa [or_comm] using hi))))
    ⟨(List.nodup_cons.mp nd).2,by simp,?_,on_short (by simp)⟩ rfl (fun _ m => m) ?_ ?_
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    · simp [On,hy]
    · unfold On; decide
    · unfold On; decide
  · simp [Ne.symm hy.2.2.2.1]
  · simp [Ne.symm hy.2.2.2.2]

private theorem choices (main : Main) (first : Anchor) (last : Late)
    {y : Cell} (nd : [y,31,62].Nodup) (out : y ∉ [33,91]) :
    ∃ t, t ∉ [y,31,62] ∧ t ∉ [33,91] ∧ Safe (On [y,31,62]) (On [t,91,33]) := by
  have cases : ∀ y : Cell, [y,31,62].Nodup → y ∉ [33,91] →
      y ∈ starts ∨ (turn y ∈ starts ∧ 124 ∉ [y,31,62]) := by
    decide +kernel
  rcases cases y nd out with yes | ⟨flip,miss⟩
  · refine ⟨0,?_,by decide,?_⟩
    · have h := (table _ yes).2.1
      simp at h
      simp [Ne.symm h.1]
    · apply (selected main first last yes).more_defense
      intro i hi
      simp only [On,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
      exact hi.elim (fun m => .inr (.inl m)) (fun m => m.elim (fun z => .inr (.inr z)) Or.inl)
  · refine ⟨124,miss,by decide,?_⟩
    obtain ⟨g,iso⟩ := reversible [.layers,.inner,.layers]
    have saved := (selected main first last flip).relabel iso.symm
    rw [on_map iso,on_map iso] at saved
    have twice : ∀ i : Cell, turn (turn i) = i := by decide +kernel
    change Safe (On [turn (turn y),turn 31,turn 62]) (On [turn 91,turn 33,turn 0]) at saved
    rw [twice] at saved
    apply saved.more_defense
    exact (by unfold On; intro i; revert i; decide +kernel)

private def LineUp (x s t u v : Cell) : Prop :=
  ∀ y : Cell, [y,x,62].Nodup → y ∉ [0,s,t,u,v] →
    Safe (On [y,x,62]) (On [t,s,0])


private def Second (x : Cell) :=
  ∃ s : Cell, s ∉ [x,62] ∧ s ∉ [0] ∧ Safe (On [x,62]) (On [s,0])

private theorem both {x s t u v d e f : Cell} (fresh : x ∉ [62])
    (a : LineUp x s t u v) (b : LineUp x s d e f)
    (avoid : x ∉ [s,t,d])
    (good : s ∉ [0,62] ∧ t ∉ [0,s,62] ∧ d ∉ [0,s,62] ∧ ∀ j ∈ [t,u,v], j ∉ [d,e,f]) :
    Second x := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at avoid
  have ok : s ≠ 0 ∧ s ≠ 62 := by simpa using good.1
  refine ⟨s, by simp [Ne.symm avoid.1,ok.2], by simp [ok.1],short_step (by simp) ?_⟩
  intro y hy oy
  have nd : [y,x,62].Nodup := List.nodup_cons.mpr ⟨hy,List.nodup_cons.mpr ⟨fresh,by simp⟩⟩
  have useOne {k i j : Cell} (line : LineUp x s k i j) (leg : k ∉ [0,s,62])
      (notX : x ≠ k) (openY : y ∉ [k,i,j]) :
      ∃ p, p ∉ [y,x,62] ∧ p ∉ [s,0] ∧ Safe (On [y,x,62]) (On [p,s,0]) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at leg openY oy
    exact ⟨k, by simp [Ne.symm openY.1,Ne.symm notX,leg.2.2], by simp [leg.1,leg.2.1],
      line y nd (by simp [oy.1,oy.2,openY.1,openY.2.1,openY.2.2])⟩
  by_cases hit : y ∈ [t,u,v]
  · exact useOne b good.2.2.1 avoid.2.2 (good.2.2.2 _ hit)
  exact useOne a good.2.1 avoid.2.1 hit


private theorem different (main : Main) (first : Anchor) (last : Late)
    (ms : List CubeMove) {x : Cell} (ok : act ms 62 = 62 ∧ act ms 31 = x ∧
      (∀ p ∈ [91,33], act ms p ∈ [124,0]) ∧ (∀ p ∈ [124,0], ∃ i ∈ [91,33], act ms i = p))
    (_fresh : x ∉ [62]) (leg : 124 ∉ [x,62]) : Second x := by
  refine ⟨124, leg,by decide,short_step (by simp) ?_⟩
  intro y hy oy
  obtain ⟨g,iso⟩ := reversible ms
  have nd : [g y,31,62].Nodup := by
    have neq : g y ≠ 31 ∧ g y ≠ 62 := by
      constructor <;> intro eq
      · exact hy (List.mem_cons.mpr (.inl ((iso.right y).symm.trans ((congrArg (act ms) eq).trans ok.2.1))))
      · exact hy (List.mem_cons.mpr (.inr (List.mem_singleton.mpr ((iso.right y).symm.trans ((congrArg (act ms) eq).trans ok.1)))))
    simp [neq]
  obtain ⟨t,leg1,leg2,saved⟩ := choices main first last nd (by
    intro inside
    have hit := ok.2.2.1 (g y) (by simpa [or_comm] using inside)
    rw [iso.right] at hit
    exact oy hit)
  have avoid : act ms t ∉ [y,x,62] := by
    have eq : [y,x,62] = [g y,31,62].map (act ms) := by simp [iso.right,ok.1,ok.2.1]
    rw [eq]
    intro member
    obtain ⟨p,hp,e⟩ := List.mem_map.mp member
    have same : p = t := by simpa only [iso.left] using congrArg g e
    exact leg1 (same ▸ hp)
  have free : act ms t ∉ [124,0] := by
    intro mem
    obtain ⟨i,hi,e⟩ := ok.2.2.2 _ mem
    have same : i = t := by simpa only [iso.left] using congrArg g e
    exact leg2 (by simpa [or_comm,same] using hi)
  refine ⟨_,avoid,free,?_⟩
  have go := saved.relabel iso.symm
  rw [on_map iso,on_map iso] at go
  simp only [List.map_cons,List.map_nil,iso.right,ok.1,ok.2.1] at go
  apply go.more_defense
  intro p hp
  rcases List.mem_cons.mp hp with eq | old
  · exact List.mem_cons.mpr (.inl eq)
  apply List.mem_cons_of_mem
  rcases List.mem_cons.mp old with rfl | old
  · exact ok.2.2.1 _ (by simp)
  obtain rfl := List.mem_singleton.mp old
  exact ok.2.2.1 _ (by simp)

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


theorem special (main : Main) (first : Anchor) (last : Late) {x : Cell}
    (hit : x ∈ [24,104,120]) :
    ∃ s : Cell, s ∉ [x,62] ∧ s ∉ [0] ∧ Safe (On [x,62]) (On [s,0]) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · exact different main first last [.flipX,.swapXY,.swapYZ,.inner,.layers] (by decide +kernel) (by decide) (by decide)
  · exact different main first last [.flipX,.swapXY,.inner,.layers] (by decide +kernel) (by decide) (by decide)
  · exact different main first last [.flipX,.inner,.layers] (by decide +kernel) (by decide) (by decide)

theorem centerFrom (main : Main) (normalPlan : NormalPlan) (first : Anchor) (last : Late) :
    CenterDefense := by
  have normal := normal main normalPlan
  unfold CenterDefense
  rw [one_on,one_on]
  apply short_step (by simp)
  intro x hx ox
  change Second x
  by_cases h24 : x = 24
  · subst x
    exact different main first last [.flipX,.swapXY,.swapYZ,.inner,.layers] (by decide +kernel) hx (by decide)
  by_cases h104 : x = 104
  · subst x
    exact different main first last [.flipX,.swapXY,.inner,.layers] (by decide +kernel) hx (by decide)
  by_cases h120 : x = 120
  · subst x
    exact different main first last [.flipX,.inner,.layers] (by decide +kernel) hx (by decide)
  have c0 : Three 24 104 33 91 := transport normal [] (by decide +kernel)
  have c1 : Three 24 120 41 83 := transport normal [.swapXY] (by decide +kernel)
  have c2 : Three 104 24 33 91 := transport normal [.swapYZ] (by decide +kernel)
  have c3 : Three 104 120 81 43 := transport normal [.swapXY,.swapYZ] (by decide +kernel)
  have c4 : Three 120 24 41 83 := transport normal [.swapYZ,.swapXY] (by decide +kernel)
  have c5 : Three 120 104 81 43 := transport normal [.swapXY,.swapYZ,.swapXY] (by decide +kernel)
  by_cases a : x = 41 ∨ x = 83
  · rcases a with rfl | rfl
    · have left : LineUp 41 104 24 33 91 := fun y nd => c2 41 y nd (by decide)
      have right : LineUp 41 104 120 81 43 := fun y nd => c3 41 y nd (by decide)
      exact both hx left right (by decide) (by decide)
    · have left : LineUp 83 104 24 33 91 := fun y nd => c2 83 y nd (by decide)
      have right : LineUp 83 104 120 81 43 := fun y nd => c3 83 y nd (by decide)
      exact both hx left right (by decide) (by decide)
  by_cases b : x = 33 ∨ x = 91
  · rcases b with rfl | rfl
    · have left : LineUp 33 120 24 41 83 := fun y nd => c4 33 y nd (by decide)
      have right : LineUp 33 120 104 81 43 := fun y nd => c5 33 y nd (by decide)
      exact both hx left right (by decide) (by decide)
    · have left : LineUp 91 120 24 41 83 := fun y nd => c4 91 y nd (by decide)
      have right : LineUp 91 120 104 81 43 := fun y nd => c5 91 y nd (by decide)
      exact both hx left right (by decide) (by decide)
  simp only [not_or] at a b
  have left : LineUp x 24 104 33 91 := fun y nd => c0 x y nd (by
    simp only [List.mem_singleton] at ox
    simp [ox,h24,h104,b.1,b.2])
  have right : LineUp x 24 120 41 83 := fun y nd => c1 x y nd (by
    simp only [List.mem_singleton] at ox
    simp [ox,h24,h120,a.1,a.2])
  exact both hx left right (by simp [h24,h104,h120]) (by decide)


end Cube5.CenterTriangle.Sharp

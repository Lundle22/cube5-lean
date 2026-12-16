import Cube5.Book

namespace Cube5.CenterTriangle
open Book

private def LineUp (x s t u v : Cell) : Prop :=
  ∀ y : Cell, [y,x,62].Nodup → y ∉ [0,s,t,u,v] →
    Safe (On [y,x,62]) (On [t,s,0])

def ExceptionPlan : Prop := ∀ y : Cell, [y,31,62].Nodup → y ∉ [0,33,91,24,104] →
  Safe (On [y,31,62]) (On [91,33,0])

private theorem exceptional (plan : ExceptionPlan) (ms : List CubeMove)
    {x t u v : Cell} (ok :
      act ms 62 = 62 ∧ act ms 31 = x ∧
      (∀ p ∈ [91,33,0], act ms p ∈ [t,124,0]) ∧
      ∀ p ∈ [0,33,91,24,104], act ms p ∈ [0,124,t,u,v]) :
    LineUp x 124 t u v := by
  obtain ⟨g, iso⟩ := reversible ms
  intro y nd hy
  have avoid : g y ∉ [0,33,91,24,104] := by
    intro hit
    have wrong := ok.2.2.2 _ hit
    rw [iso.right] at wrong
    exact hy wrong
  have distinct : [g y,31,62].Nodup := by
    have same : [g y,31,62].map (act ms) = [y,x,62] := by
      simp only [List.map_cons,List.map_nil,iso.right,ok.1,ok.2.1]
    rw [← same] at nd
    simp only [List.map_cons,List.map_nil] at nd
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd ⊢
    exact ⟨⟨fun eq => nd.1.1 (congrArg (act ms) eq),fun eq => nd.1.2 (congrArg (act ms) eq)⟩,
      fun eq => nd.2.1 (congrArg (act ms) eq), by simp⟩
  have cont := (plan _ distinct avoid).relabel iso.symm
  rw [on_map iso, on_map iso] at cont
  simp only [List.map_cons, List.map_nil, iso.right, ok.1, ok.2.1] at cont
  apply cont.more_defense
  intro p hp
  have hit : p ∈ [91,33,0].map (act ms) := hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hit
  exact ok.2.2.1 _ hq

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

theorem center (normal : Three 24 104 33 91) (extra : ExceptionPlan) :
    CenterDefense := by
  unfold CenterDefense
  rw [one_on,one_on]
  apply short_step (by simp)
  intro x hx ox
  change Second x
  by_cases h24 : x = 24
  · subst x
    have a : LineUp 24 124 81 33 41 := exceptional extra [.flipX,.swapXY,.swapYZ,.inner,.layers] (by decide +kernel)
    have b : LineUp 24 124 43 91 83 := exceptional extra [.flipY,.flipZ,.swapXY,.swapYZ,.layers] (by decide +kernel)
    exact both hx a b (by decide) (by decide)
  by_cases h104 : x = 104
  · subst x
    have a : LineUp 104 124 41 33 81 := exceptional extra [.flipX,.swapXY,.inner,.layers] (by decide +kernel)
    have b : LineUp 104 124 83 91 43 := exceptional extra [.flipY,.flipZ,.swapXY,.layers] (by decide +kernel)
    exact both hx a b (by decide) (by decide)
  by_cases h120 : x = 120
  · subst x
    have a : LineUp 120 124 33 41 81 := exceptional extra [.flipX,.inner,.layers] (by decide +kernel)
    have b : LineUp 120 124 91 83 43 := exceptional extra [.flipY,.flipZ,.layers] (by decide +kernel)
    exact both hx a b (by decide) (by decide)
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

end Cube5.CenterTriangle

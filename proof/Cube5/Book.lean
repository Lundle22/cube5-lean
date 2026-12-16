import Cube5.Opening
import Cube5.Symmetry

namespace Cube5
namespace Book

def act : List CubeMove → Cell → Cell
  | [] => id
  | m :: ms => act ms ∘ m.act

theorem reversible (ms : List CubeMove) :
    ∃ g, LineAutomorphism (act ms) g := by
  induction ms with
  | nil => exact ⟨id, LineAutomorphism.identity⟩
  | cons m ms ih =>
    obtain ⟨g, iso⟩ := ih
    exact ⟨_, iso.comp m.symmetry⟩

theorem on_map {f g : Cell → Cell} (iso : LineAutomorphism f g)
    (xs : List Cell) : On xs ∘ g = On (xs.map f) := by
  funext p
  apply propext
  change g p ∈ xs ↔ p ∈ xs.map f
  constructor
  · exact fun h => List.mem_map.mpr ⟨g p, h, iso.right p⟩
  · intro h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    rwa [iso.left]

/-- A sequence of legal symmetries sends the fixed center position to a
    usable third-move choice. Only the two X marks so far affect the choice. -/
theorem transport {a b c d : Cell} (canonical : Three a b c d) (ms : List CubeMove)
    {s t u v : Cell} (good :
      act ms 62 = 62 ∧ (∀ p ∈ [b,a,0], act ms p ∈ [t,s,0]) ∧
      ∀ p ∈ [0,a,b,c,d], act ms p ∈ [0,s,t,u,v]) :
    Three s t u v := by
  obtain ⟨g, iso⟩ := reversible ms
  intro x y nd hx hy
  have center : g 62 = 62 := by
    have e := iso.left 62
    rwa [good.1] at e
  have distinct : [g y,g x,62].Nodup := by
    have inj : ∀ {i j}, g i = g j → i = j := fun {i j} eq =>
      (iso.right i).symm.trans ((congrArg (act ms) eq).trans (iso.right j))
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd ⊢
    exact ⟨⟨fun eq => nd.1.1 (inj eq), fun eq => nd.1.2 (inj (eq.trans center.symm))⟩,
      fun eq => nd.2.1 (inj (eq.trans center.symm)), nd.2.2⟩
  have avoid (p : Cell) (hp : p ∉ [0,s,t,u,v]) : g p ∉ [0,a,b,c,d] := by
    intro h
    have hit := good.2.2 _ h
    rw [iso.right] at hit
    exact hp hit
  have cont := (canonical _ _ distinct (avoid x hx) (avoid y hy)).relabel iso.symm
  rw [on_map iso, on_map iso] at cont
  simp only [List.map_cons, List.map_nil, iso.right, good.1] at cont
  apply cont.more_defense
  intro p hp
  have hit : p ∈ [b,a,0].map (act ms) := hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit
  exact good.2.1 _ hq

theorem transfer (canonical : Three 91 100 83 41) (ms : List CubeMove)
    {s t u v : Cell} (good :
      act ms 62 = 62 ∧ (∀ p ∈ [100,91,0], act ms p ∈ [t,s,0]) ∧
      ∀ p ∈ [0,91,100,83,41], act ms p ∈ [0,s,t,u,v]) :
    Three s t u v := transport canonical ms good

theorem routes (c : Three 91 100 83 41) (x : Cell) :
    Routes (CenterSecond x) x := by
  have a : Three 91 41 24 100 := transfer c [.layers,.flipY,.flipZ] (by decide +kernel)
  have b : Three 91 20 43 81 := transfer c [.swapYZ] (by decide +kernel)
  have d : Three 91 81 104 20 := transfer c [.layers,.swapYZ,.flipY,.flipZ] (by decide +kernel)
  have e : Three 33 83 24 100 := transfer c [.inner,.layers,.flipX] (by decide +kernel)
  have f : Three 33 20 81 43 := transfer c [.inner,.swapYZ] (by decide +kernel)
  have g : Three 41 100 33 91 := transfer c [.flipZ] (by decide +kernel)
  have h : Three 41 43 120 4 :=
    transfer c [.inner,.layers,.swapYZ,.swapXY,.flipY] (by decide +kernel)
  have i : Three 43 20 91 33 := transfer c [.inner,.swapYZ,.flipY] (by decide +kernel)
  have j : Three 43 4 83 41 :=
    transfer c [.inner,.swapYZ,.swapXY,.flipX] (by decide +kernel)
  unfold CenterSecond
  split
  · rename_i hx
    rcases hx with rfl | rfl <;> exact routes_of_two e f (by decide) (by decide)
  split
  · rename_i hx
    rcases hx with rfl | rfl <;> exact routes_of_two g h (by decide) (by decide)
  split
  · rename_i hx
    subst x
    exact routes_of_two i j (by decide) (by decide)
  rename_i h₁ h₂ h₃
  by_cases hit : x = 83
  · subst x
    exact routes_of_two a b (by decide) (by decide)
  by_cases other : x = 43
  · subst x
    exact routes_of_two c d (by decide) (by decide)
  apply routes_of_two c b (by decide)
  simp only [not_or] at h₁ h₂
  simp [h₁.1, h₂.1, h₂.2, h₃, hit, other]

end Book

theorem center_from_three (canonical : Three 91 100 83 41) : CenterDefense :=
  center_from_routes (Book.routes canonical)

end Cube5

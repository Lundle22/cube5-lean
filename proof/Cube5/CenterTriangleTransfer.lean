import Cube5.Exchange
import Cube5.Book

namespace Cube5.CenterTriangle
open Delay Orbit AxisNext

structure Continue (b : Marks) (fixed : List Cell) : Prop where
  short : ∀ xs, CenterSet b xs → xs.length = 4 → fixed ⊆ xs → Quiet (On xs) b → Safe (On xs) b
  later : ∀ xs, CenterSet b xs → xs.length = 5 → fixed ⊆ xs →
    ∀ h, Gap (On xs) b h → Safe (On xs) (Put b h)

theorem Continue.map {b d : Marks} {fixed : List Cell} {f : Cell → Cell}
    (cont : Continue b fixed) (iso : LineAutomorphism f f) (same : b ∘ f = d)
    (fix : ∀ i ∈ fixed, f i = i) (center : f 62 = 62) : Continue d fixed := by
  subst d
  have forth {xs : List Cell} (s : CenterSet (b ∘ f) xs) (sub : fixed ⊆ xs) :
      CenterSet b (xs.map f) ∧ fixed ⊆ xs.map f := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · apply List.pairwise_map.mpr
      exact s.distinct.imp (fun {i j} ne eq => ne (by simpa only [iso.left] using congrArg f eq))
    · exact List.mem_map.mpr ⟨62,s.center,center⟩
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      exact s.apart _ hi
    · rw [← Book.on_map iso,iso.win]
      exact s.clear
    · intro i hi
      exact List.mem_map.mpr ⟨i,sub hi,fix i hi⟩
  have back (xs : List Cell) : On (xs.map f) ∘ f = On xs := by
    rw [← Book.on_map iso]
    funext i
    simp only [Function.comp_apply,iso.left]
  constructor
  · intro xs s n sub calm
    obtain ⟨sys,inc⟩ := forth s sub
    have quiet : Quiet (On (xs.map f)) b := by
      rw [← Book.on_map iso]
      intro p hp
      rw [iso.put,iso.win]
      apply calm (f p)
      exact ⟨hp.1,by simpa only [Function.comp_apply,iso.left] using hp.2⟩
    have safe := (cont.short _ sys (by simpa using n) inc quiet).relabel iso
    rwa [back] at safe
  · intro xs s n sub h gap
    obtain ⟨sys,inc⟩ := forth s sub
    have danger : Gap (On (xs.map f)) b (f h) := by
      rw [← Book.on_map iso]
      refine ⟨⟨?_,gap.1.2⟩,?_⟩
      · simpa only [Function.comp_apply,iso.left] using gap.1.1
      rw [iso.put,iso.left,iso.win]
      exact gap.2
    have safe := (cont.later _ sys (by simpa using n) inc (f h) danger).relabel iso
    rwa [back,← iso.put] at safe

end Cube5.CenterTriangle

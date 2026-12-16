import Cube5.CenterTriangleCore
import Cube5.CenterTriangleTransfer

namespace Cube5.CenterTriangle
open Delay Orbit AxisNext

variable {b : Marks} {xs fixed : List Cell} {p h u t : Cell}

theorem Route.continueWith (r : Route b t fixed) (main : Main) : Continue b fixed :=
  ⟨fourth main r,after_gap main r⟩

/-- If O4 must block elsewhere, play O5 at either surviving template cell.
    The continuation is exactly the same one as playing the two in reverse. -/
private theorem resume (cont : Continue (Put b t) fixed) (s : CenterSet b xs)
    (len : xs.length = 4) (held : fixed ⊆ xs) (g : Gap (On xs) b h)
    (ft : Free (On xs) b t) (th : t ≠ h)
    (legal : Free (On xs) (Put b h) p) (pt : p ≠ t)
    (clear : ¬ Win (On (p :: xs))) : Answer (On (p :: xs)) (Put b h) := by
  have outside : t ∉ p :: xs := fun m => (List.mem_cons.mp m).elim (Ne.symm pt) ft.1
  have now := putSet (extend s ⟨legal.1,fun e => legal.2 (.inr e)⟩ clear) outside
  refine .inr ⟨t,⟨outside,fun e => e.elim th ft.2⟩,?_⟩
  rw [putSwitch]
  exact cont.later _ now (by simp [len]) (fun _ m => List.mem_cons_of_mem p (held m))
    h (addGap g (fun e => legal.2 (.inl e)) th)

def Geometry (b : Marks) (fixed : List Cell) (u t : Cell) : Prop :=
  ∀ l ∈ lines, (∀ i ∈ fixed, i ∈ l) → (u ∈ l ↔ t ∈ l) ∨ ∃ i ∈ l, b i

private theorem reserve (geom : Geometry b fixed u t) (s : CenterSet b xs)
    (len : xs.length = 4) (held : fixed ⊆ xs) (room : ¬ (u ∈ xs ∧ t ∈ xs))
    (g : Gap (On xs) b h) (uh : u ≠ h) (th : t ≠ h) : u ∉ xs ∧ t ∉ xs := by
  obtain ⟨l,hl,fill⟩ := g.2
  have sub (i : Cell) (hi : i ∈ xs) : i ∈ l := by
    apply Classical.byContradiction
    intro missing
    have small : l.length ≤ ((h :: xs).erase i).length :=
      cover_length (line_cells l hl).2 (fun j hj =>
        (List.mem_erase_of_ne (fun e : j = i => missing (e ▸ hj))).mpr
          (List.mem_cons.mpr (fill j hj)))
    rw [List.length_erase_of_mem (List.mem_cons_of_mem h hi),List.length_cons,
      len,(line_cells l hl).1] at small
    contradiction
  rcases geom l hl (fun i m => sub i (held m)) with pair | ⟨i,hi,old⟩
  · exact ⟨fun m => room ⟨m,(fill t (pair.mp (sub u m))).resolve_left th⟩,
      fun m => room ⟨(fill u (pair.mpr (sub t m))).resolve_left uh,m⟩⟩
  exact False.elim ((fill i hi).elim (fun e => g.1.2 (e ▸ old)) (fun m => s.apart i m old))

private theorem settle (cont : Continue (Put b t) fixed) (s : CenterSet b xs)
    (len : xs.length = 4) (held : fixed ⊆ xs) (ft : Free (On xs) b t)
    (calm : Quiet (On xs) (Put b t)) : Answer (On xs) b :=
  .inr ⟨t,ft,cont.short _ (putSet s ft.1) len held calm⟩

private theorem choose (left : Continue (Put b u) fixed) (right : Continue (Put b t) fixed)
    (diff : u ≠ t) (fu : ¬ b u) (ft : ¬ b t) (geom : Geometry b fixed u t)
    (s : CenterSet b xs) (len : xs.length = 4) (held : fixed ⊆ xs)
    (room : ¬ (u ∈ xs ∧ t ∈ xs)) : Answer (On xs) b := by
  by_cases danger : ∃ h, Gap (On xs) b h
  · obtain ⟨h,g⟩ := danger
    have calm := blocked (by omega) s.clear g
    by_cases uh : u = h
    · subst h
      exact settle left s len held g.1 calm
    by_cases th : t = h
    · subst h
      exact settle right s len held g.1 calm
    obtain ⟨hu,ht⟩ := reserve geom s len held room g uh th
    refine .inr ⟨h,g.1,Safe.of_step s.clear (.inr ?_)⟩
    intro p legal
    have clear := calm p legal
    rw [put_on] at clear ⊢
    refine ⟨clear,?_⟩
    by_cases first : p = u
    · subst p
      exact resume right s len held g ⟨ht,ft⟩ th legal diff clear
    exact resume left s len held g ⟨hu,fu⟩ uh legal first clear
  have calm (z : Cell) : Quiet (On xs) (Put b z) :=
    fun p f w => danger ⟨p,⟨f.1,fun e => f.2 (.inr e)⟩,w⟩
  by_cases taken : u ∈ xs
  · exact settle right s len held ⟨fun m => room ⟨taken,m⟩,ft⟩ (calm t)
  exact settle left s len held ⟨taken,fu⟩ (calm u)

theorem three (left : Continue (Put b u) fixed) (right : Continue (Put b t) fixed)
    (diff : u ≠ t) (fu : ¬ b u) (ft : ¬ b t) (geom : Geometry b fixed u t)
    (s : CenterSet b xs) (len : xs.length = 3) (held : fixed ⊆ xs)
    (hu : u ∉ xs) (ht : t ∉ xs) : Safe (On xs) b := by
  apply Safe.of_step s.clear
  right
  intro p legal
  rw [put_on]
  have clear : ¬ Win (On (p :: xs)) := on_short (by simp [len])
  refine ⟨clear,choose left right diff fu ft geom (extend s legal clear)
    (by simp [len]) (fun _ e => List.mem_cons_of_mem p (held e)) ?_⟩
  intro both
  exact diff (((List.mem_cons.mp both.1).resolve_right hu).trans
    ((List.mem_cons.mp both.2).resolve_right ht).symm)

end Cube5.CenterTriangle

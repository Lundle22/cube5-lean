import Cube5.FamilySideForest81
import Cube5.FamilySideForest33
import Cube5.FamilySideForestMore
import Cube5.AxisNextOutside

namespace Cube5.FamilySide.Bulk
open Outside Enter Delay

def Active (a : Marks) : Prop :=
  Forest.Fits a ∨ Forest33.Fits a ∨ ForestMore.Fits a

def Covered (a : Marks) : Prop :=
  ∃ f g, LineAutomorphism f g ∧ full ∘ f = full ∧ Active (a ∘ g)

private theorem direct {a : Marks} (h : Active a) :
    ∃ q, Free a full q ∧ Safe a (Put full q) := by
  have same : full = On [31,124,0,62] := put_on [124,0,62] 31
  rw [same]
  rcases h with first | second | third
  · refine ⟨81, ⟨fun bad => ?_, by unfold On; decide⟩, ?_⟩
    · exact (show (81 : Cell) ∉ Forest.allowed by decide +kernel) (first.support _ bad)
    · rw [put_on]
      exact Forest.safe first
  · refine ⟨33, ⟨fun bad => ?_, by unfold On; decide⟩, ?_⟩
    · exact (show (33 : Cell) ∉ Forest33.allowed by decide +kernel) (second.support _ bad)
    · rw [put_on]
      exact Forest33.safe second
  · refine ⟨81, ⟨fun bad => ?_, by unfold On; decide⟩, ?_⟩
    · exact (show (81 : Cell) ∉ ForestMore.allowed by decide +kernel) (third.support _ bad)
    · rw [put_on]
      exact ForestMore.safe third

theorem answer {a : Marks} (h : Covered a) :
    ∃ q, Free a full q ∧ Safe a (Put full q) := by
  obtain ⟨f,g,iso,fixed,active⟩ := h
  obtain ⟨q,free,safe⟩ := direct active
  have back : (a ∘ g) ∘ f = a := by
    funext p
    simp only [Function.comp_apply,iso.left]
  refine ⟨g q,⟨free.1,?_⟩,?_⟩
  · intro old
    have t := congrFun fixed (g q)
    rw [Function.comp_apply,iso.right] at t
    exact free.2 (t.symm ▸ old)
  · have next := safe.relabel iso
    rw [back] at next
    rw [← fixed,iso.put,iso.right]
    exact next

/-- If the diagonal is closed at 93, any forced block agrees with the
    witness response. Every future move is covered by local strategies. -/
theorem hold {a : Marks} (has : a 93) (h : Covered a) : Hold a full := by
  obtain ⟨q,free,safe⟩ := answer h
  have ans : Answer a full := .inr ⟨q,free,safe⟩
  refine ⟨safe.noWin,ans,?_⟩
  intro p gap
  refine AxisNext.forced gap ?_ ans
  have quiet : Quiet full (On [93]) := by
    unfold full base
    rw [put_on]
    exact Certificate.protected_quiet (by decide +kernel)
  intro i legal
  apply quiet i
  refine ⟨legal.2,?_⟩
  intro hit
  have eq : i = 93 := by simpa [On] using hit
  exact legal.1 (eq.symm ▸ has)

theorem finishSingle
    (rest : ∀ xs : List Cell, xs.length = 4 → Clear xs → ¬ Win (On (93 :: xs)) →
      ¬ Covered (On (93 :: xs)) → Hold (On (93 :: xs)) full) :
    Single := by
  intro xs len c no
  by_cases done : Covered (On (93 :: xs))
  · exact hold List.mem_cons_self done
  exact rest xs len c no done

end Cube5.FamilySide.Bulk

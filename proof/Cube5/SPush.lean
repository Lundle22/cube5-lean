import Cube5.SPushRows
import Cube5.SPushFHSet
import Cube5.SPushHSet
import Cube5.Defenses

namespace Cube5.SPush
open Orbit Delay Outside Defenses

def recipes : List Recipe := Set.recipes ++ DSet.recipes ++ HSet.recipes ++ FHSet.recipes

theorem checked : Valid recipes :=
  SPush.append (SPush.append (SPush.append Set.checked DSet.checked) HSet.checked) FHSet.checked

/-- Only request replies to X5 boards that avoid all prior certificates.
Different move orders may give the same marked board. -/
def Requested (ys : List Cell) : Prop :=
  ys.Nodup ∧ ¬ Covered recipes (On ys) ∧
  ∃ xs, SingleSample xs ∧ Minimum SingleSample full xs ∧ ¬ FamilySide.checked xs ∧
    ∃ p, Free (On xs) full p ∧ ¬ FamilySide.Bulk.Covered (On (p :: xs)) ∧
      On ys = On (p :: xs)

def Pending : Prop :=
  ∀ ys, Requested ys → Minimum Requested full ys → Answer (On ys) full

private theorem answer_map {a b : Marks} {f g : Cell → Cell} (iso : LineAutomorphism f g)
    (ans : Answer a b) : Answer (a ∘ f) (b ∘ f) := by
  rcases ans with no | ⟨q, free, safe⟩
  · exact .inl fun i hi => no (f i) hi
  refine .inr ⟨g q, ?_, ?_⟩
  · change Free a b (f (g q))
    rwa [iso.right]
  rw [iso.put, iso.right]
  exact safe.relabel iso


theorem expandBook (given : Pending) (xs : List Cell) (ok : Requested xs) :
    Answer (On xs) full := by
  induction xs using WellFounded.induction (measure rank).wf with
  | h xs smaller =>
    by_cases minimal : Minimum Requested full xs
    · exact given xs ok minimal
    apply Classical.byContradiction
    intro bad
    apply minimal
    intro ys member f g sym same relabel
    apply Nat.le_of_not_gt
    intro strict
    have ans := answer_map sym (smaller ys strict member)
    rw [same,relabel] at ans
    exact bad ans


theorem single (given : Pending) : Defenses.SingleRest := by
  intro xs entry mini notDone p legal waiting
  by_cases done : Covered recipes (On (p :: xs))
  · exact answer checked done
  exact expandBook given (p :: xs)
    ⟨List.nodup_cons.mpr ⟨legal.1,entry.1.distinct⟩,
      done,xs,entry,mini,notDone,p,legal,waiting,rfl⟩

end Cube5.SPush

#print axioms Cube5.SPush.checked
#print axioms Cube5.SPush.single

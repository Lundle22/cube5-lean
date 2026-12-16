import Cube5.NetworkPlan
import Cube5.AxisNextOutside

namespace Cube5.SPushNet
open Packed Network Outside

/-- A second response cell is available to each slot in this family.
Independence of the labels on the X moves guarantees a matching. -/
def Ready (p : Plan) := Responds [93] [31,124,0,62] p.g p.roots p.ws
def Proven (ps : List Plan) := ∀ p ∈ ps, Ready p

theorem empty : Proven [] := by simp [Proven]

theorem add {p : Plan} {ps : List Plan} (a : Ready p) (b : Proven ps) :
    Proven (p :: ps) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | h
  · exact a
  · exact b _ h

theorem append {xs ys : List Plan} (a : Proven xs) (b : Proven ys) :
    Proven (xs ++ ys) :=
  fun i hi => (List.mem_append.mp hi).elim (a i) (b i)

def Covered (ps : List Plan) (a : Marks) : Prop :=
  ∃ f g ds, LineAutomorphism f g ∧ full ∘ f = full ∧
    On (ds ++ [93]) ∘ f = a ∧ Network.Covers ps ds

theorem answer {ps : List Plan} (checked : Proven ps) {a : Marks}
    (h : Covered ps a) : Delay.Answer a full := by
  obtain ⟨f,g,ds,iso,fixed,eq,p,mem,sub,free⟩ := h
  have proof := checked p mem ds sub free
  have same : full = On [31,124,0,62] := put_on [124,0,62] 31
  rw [← same] at proof
  have transfer : Delay.Answer (On (ds ++ [93]) ∘ f) (full ∘ f) := by
    rcases proof with no | ⟨q,openCell,safe⟩
    · exact .inl fun i hi => no (f i) hi
    refine .inr ⟨g q, ?_, ?_⟩
    · change Free (On (ds ++ [93])) full (f (g q))
      rwa [iso.right]
    rw [iso.put,iso.right]
    exact safe.relabel iso
  rwa [eq,fixed] at transfer

end Cube5.SPushNet

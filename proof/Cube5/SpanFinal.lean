import Cube5.DeepCore
import Cube5.NetworkSpan

namespace Cube5.Network.Span
open Delay Pairs Packed QuadMask Deep

def Already (e : Entry) := ∀ r u : Cell, e.2.2.testBit (atPair r u) = true →
    Win (On (u :: r :: e.2.1 :: e.1 :: xbase))

def Lost (es : List Entry) := ∀ e ∈ es, Already e
def Shown (x : Cell) (s : List Cell) := ∃ es, Series x s es ∧ Lost es
def Complete (s : List Cell) := ∃ es, Cover s es ∧ Lost es

variable {s : List Cell} {x y r u : Cell} {m k : Nat}

theorem dead {es : List Entry} {a : Marks} (h : Lost es) (hole : Missing es a) : Win a := by
  obtain ⟨e,m,r,u,hit,eq⟩ := hole
  rw [← eq]
  exact h _ m r u hit

theorem beginRow (x : Cell) (s : List Cell) (n : s.length < 3) : Shown x s :=
  ⟨[],start n x,by simp [Lost]⟩

theorem row (now : Block x y s k) (exclude : Already (x,y,k))
    (tail : Shown x s) : Shown x (y :: s) := by
  obtain ⟨es,proof,loss⟩ := tail
  refine ⟨_,extend now proof,?_⟩
  intro e mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact exclude
  exact loss e h

theorem fullRow (now : Block x y s 0) (tail : Shown x s) :
    Shown x (y :: s) := row now (by simp [Already]) tail

theorem actual (x y r u : Cell) (l : List Cell)
    (win : l ∈ lines ∧ l ⊆ u :: r :: y :: x :: xbase) :
    Already (x,y,edge r u) := by
  intro a b hit
  change (edge r u).testBit (atPair a b) = true at hit
  simp only [edge,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hit
  have same : (a = r ∧ b = u) ∨ (a = u ∧ b = r) := by
    unfold atPair at hit
    rcases hit with eq | eq
    · left; constructor <;> apply Fin.ext <;> omega
    right; constructor <;> apply Fin.ext <;> omega
  refine ⟨l,win.1,?_⟩
  rcases same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact win.2
  intro i hi
  have mem := win.2 hi
  simpa only [On,List.mem_cons,or_left_comm] using mem

theorem joinRow (present : Shown x s) (further : Complete s) : Complete (x :: s) := by
  obtain ⟨es,p,h⟩ := present
  obtain ⟨fs,q,g⟩ := further
  refine ⟨_,next p q,?_⟩
  intro e he
  exact (List.mem_append.mp he).elim (h _) (g _)

theorem restEmpty (s : List Cell) (last : ∀ i ∈ s, i ∉ CenterTriangle.Sharp.starts) :
    Complete s := ⟨[],stop last,by simp [Lost]⟩

theorem finishOrder (h : Complete s) (ok : space ⊆ s) : Complete space := by
  obtain ⟨es,p,b⟩ := h
  exact ⟨es,orderedCover p ok,b⟩

end Cube5.Network.Span
#print axioms Cube5.Network.Span.joinRow
#print axioms Cube5.Network.Span.actual

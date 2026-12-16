import Cube5.NetworkFinish
import Cube5.SharpSeat

namespace Cube5.Network.Span
open Delay Pairs Packed QuadMask CenterTriangle.Sharp

abbrev Entry := Cell × Cell × Nat
abbrev xbase := Seat.base
abbrev defense : List Cell := 112 :: 41 :: Seat.before

/-- Every record denotes exact four-cell exceptions, without fixing the
    temporal order in which those four X cells were played. -/
def Missing (es : List Entry) (a : Marks) :=
  ∃ e ∈ es, ∃ r u : Cell, e.2.2.testBit (atPair r u) = true ∧
    On (u :: r :: e.2.1 :: e.1 :: xbase) = a

def Ready (es : List Entry) (a : Marks) :=
  Answer a (On defense) ∨ Missing es a

def Block (x y : Cell) (s : List Cell) (m : Nat) :=
  ∀ r ∈ s, ∀ u ∈ s, r ≠ u →
    Answer (On (u :: r :: y :: x :: xbase)) (On defense) ∨ m.testBit (atPair r u) = true

def Series (x : Cell) (s : List Cell) (es : List Entry) :=
  ∀ ds : List Cell, ds ⊆ s → ds.length = 3 → ds.Nodup →
    Ready es (On (ds ++ x :: xbase))

def Cover (s : List Cell) (es : List Entry) :=
  ∀ ds : List Cell, ds ⊆ s → ds.length = 4 → ds.Nodup →
    (∃ i ∈ ds, i ∈ starts) → Ready es (On (ds ++ xbase))

def check (s : List Cell) (m keep : Nat) : Bool :=
  let all := raster (lineMask s) s
  ((m ||| keep ||| diagonal s) &&& all) == all

variable {x y : Cell} {s ds : List Cell} {m k : Nat} {es fs : List Entry}

private theorem ordered {r u : Cell} (ne : r ≠ u) (xs : List Cell) :
    (diagonal xs).testBit (atPair r u) = false := by
  induction xs with
  | nil => simp [diagonal]
  | cons z zs ih =>
    have a : atPair z z ≠ atPair r u := by
      unfold atPair
      intro eq
      apply ne
      apply Fin.ext
      omega
    simp [diagonal,Nat.testBit_or,Nat.testBit_two_pow,a,ih]

theorem completeBlock (a : Answered x y m) (ok : check s m k = true) : Block x y s k := by
  intro r hr u hu ne
  have yes := (raster_spec s s r u).mpr ⟨hr,hu⟩
  simp only [check,beq_iff_eq] at ok
  rw [← ok,Nat.testBit_and,Nat.testBit_or,Nat.testBit_or,ordered ne,
      Bool.or_false,Bool.and_eq_true,Bool.or_eq_true] at yes
  exact yes.1.imp_left (a _ _)

private theorem grow {a : Marks} (sub : es ⊆ fs) (ok : Ready es a) : Ready fs a := by
  rcases ok with done|⟨e,hit,w⟩
  · exact .inl done
  exact .inr ⟨e,sub hit,w⟩

private theorem move {ts : List Cell} (hit : x ∈ ds) :
    On (ds ++ ts) = On (ds.erase x ++ x :: ts) := by
  funext i
  apply propext
  simp only [On,List.mem_append,(List.perm_cons_erase hit).mem_iff,List.mem_cons]
  simp [or_assoc,or_left_comm,or_comm]

private theorem remove (sub : ds ⊆ x :: s) (nd : ds.Nodup) : ds.erase x ⊆ s := by
  intro i hi
  obtain ⟨ne,has⟩ := nd.mem_erase_iff.mp hi
  exact (List.mem_cons.mp (sub has)).resolve_left ne

private theorem skip (sub : ds ⊆ x :: s) (miss : x ∉ ds) : ds ⊆ s := by
  intro i hi
  exact (List.mem_cons.mp (sub hi)).resolve_left (fun eq => miss (eq ▸ hi))

theorem start (little : s.length < 3) (x : Cell) : Series x s [] := by
  intro ds sub n nd
  have h := cover_length nd sub
  omega

theorem extend (current : Block x y s k) (rest : Series x s es) :
    Series x (y :: s) ((x,y,k) :: es) := by
  intro ds sub n nd
  by_cases hit : y ∈ ds
  · rw [move hit]
    have len := List.length_erase_of_mem hit
    have fresh := nd.erase y
    have inc := remove sub nd
    generalize ds.erase y = t at len fresh inc ⊢
    match t with
    | [u,r] =>
      have ne : r ≠ u := fun eq => (List.nodup_cons.mp fresh).1 (by simp [eq])
      rcases current r (inc (by simp)) u (inc (by simp)) ne with ans|memb
      · exact .inl ans
      exact .inr ⟨(x,y,k),List.mem_cons_self,r,u,memb,rfl⟩
    | [] => simp [n] at len
    | [_] => simp [n] at len
    | _ :: _ :: _ :: _ => simp [n] at len
  exact grow (fun _ mem => List.mem_cons_of_mem _ mem) (rest _ (skip sub hit) n nd)

theorem stop (last : ∀ i ∈ s, i ∉ starts) : Cover s [] := by
  rintro ds sub _ _ ⟨i,hi,hs⟩
  exact False.elim (last i (sub hi) hs)

theorem next (current : Series x s es) (rest : Cover s fs) :
    Cover (x :: s) (es ++ fs) := by
  intro ds sub n nd anchor
  by_cases hit : x ∈ ds
  · rw [move hit]
    exact grow (fun _ mem => List.mem_append_left _ mem)
      (current _ (remove sub nd) (by rw [List.length_erase_of_mem hit,n]) (nd.erase x))
  exact grow (fun _ mem => List.mem_append_right _ mem) (rest _ (skip sub hit) n nd anchor)

abbrev space : List Cell := (List.finRange 125).filter fun i =>
  decide (i ∉ xbase ∧ i ∉ defense)

theorem orderedCover (proof : Cover s es) (total : space ⊆ s) : Cover space es := by
  intro ds sub
  exact proof _ (List.Subset.trans sub total)

end Cube5.Network.Span
#print axioms Cube5.Network.Span.orderedCover
#print axioms Cube5.Network.Span.next
#print axioms Cube5.Network.Span.extend
#print axioms Cube5.Network.Span.completeBlock

import Cube5.NetStampDouble

namespace Cube5.MainForcedOff
open Network Packed QuadMask Delay NetStamp NetStamp.Rows

private theorem off {r u : Cell} (ne : r ≠ u) (n : Nat) :
    (diagonal n).testBit (atPair r u) = false := by
  induction n with
  | zero => simp [diagonal]
  | succ n ih =>
    have diff : 128*n+n ≠ atPair r u := by
      intro eq
      apply ne
      apply Fin.ext
      unfold atPair at eq
      omega
    simp [diagonal,Nat.testBit_or,Nat.testBit_two_pow,diff,ih]

theorem allPairs {xs ys : List Cell} {m : Nat}
    (normal : Double.Report xs ys m)
    (complete : Double.enough xs ys m)
    (small : xs.length + ys.length < 123)
    (r : Cell) (fr : Free (On xs) (On ys) r) : Safe (On (r :: xs)) (On ys) := by
  apply Double.step _ (by simp; omega)
  intro u fu
  have hr : r ∈ Double.space xs ys :=
    List.mem_filter.mpr ⟨in_board _,decide_eq_true fr⟩
  have hu : u ∈ Double.space xs ys := List.mem_filter.mpr ⟨in_board _,decide_eq_true
    ⟨fun t => fu.1 (List.mem_cons_of_mem _ t),fu.2⟩⟩
  have ne : r ≠ u := fun e => fu.1 (List.mem_cons.mpr (.inl e.symm))
  have bit := (raster_spec _ _ _ _).mpr ⟨hr,hu⟩
  unfold Double.enough at complete
  rw [← complete,Nat.testBit_and,Nat.testBit_or,off ne,Bool.or_false,Bool.and_eq_true] at bit
  exact normal r u bit.1

theorem few {xs ys : List Cell} (r u z : Cell) (ok : z ∉ u :: r :: xs ++ ys)
    (can : Safe (On (u :: r :: xs)) (On (z :: ys))) :
    Double.Report xs ys (raster (lineMask [u]) [r] ||| raster (lineMask [r]) [u]) := by
  have answer : Answer (On (u :: r :: xs)) (On ys) := by
    simp only [List.mem_append, not_or] at ok
    exact .inr ⟨z,ok,by rwa [put_on]⟩
  intro p q h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h|h
  · obtain ⟨rfl,rfl⟩ : p = r ∧ q = u := by simpa using (raster_spec [r] [u] p q).mp h
    exact answer
  · obtain ⟨e1,e2⟩ : p = u ∧ q = r := by simpa using (raster_spec [u] [r] p q).mp h
    subst p q
    have perm : On (r :: u :: xs) = On (u :: r :: xs) := by
      funext i
      simp [On,or_comm,or_left_comm,or_assoc]
    rwa [perm]

end Cube5.MainForcedOff
#print axioms Cube5.MainForcedOff.allPairs

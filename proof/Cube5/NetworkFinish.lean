import Cube5.NetworkPairs
import Cube5.EAttackC

namespace Cube5.Network.Pairs
open Delay Packed QuadMask CenterTriangle.Sharp.Seat
variable {x y : Cell} {m n : Nat}

theorem merge (a : Answered x y m) (b : Answered x y n) : Answered x y (m ||| n) := by
  intro r u hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  exact hit.elim (a _ _) (b _ _)

theorem rect (cert : Cert base (112 :: 41 :: before) m) (x y : Cell) :
    Answered x y (slice m x y) := by
  intro r u hit
  obtain ⟨z,h,k,s⟩ := select cert x y r u hit
  exact .inr ⟨z,⟨h,k⟩,by rwa [put_on]⟩

theorem save (v : Nat) (a : Answered x y m) (eq : m = v) : Answered x y v := eq ▸ a

private theorem vacant {xs ys : List Cell} (small : xs.length + ys.length < 14) :
    ∃ i, Free (On xs) (On ys) i := by
  apply Classical.byContradiction
  intro no
  let test : List Cell := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  have hit : test ⊆ xs ++ ys := by
    intro i _
    by_cases a : i ∈ xs
    · exact List.mem_append_left _ a
    exact List.mem_append_right _ (Classical.byContradiction (fun b => no ⟨i,a,b⟩))
  have n := cover_length (l := test) (by decide) hit
  rw [List.length_append] at n
  exact Nat.not_le_of_lt small n

theorem step {xs ys : List Cell} (small : xs.length + ys.length < 13)
    (all : ∀ r, Free (On xs) (On ys) r → Answer (On (r :: xs)) (On ys)) :
    Safe (On xs) (On ys) := by
  have none (r) (h : Free (On xs) (On ys) r) : ¬ Win (Put (On xs) r) := by
    rw [put_on]
    rcases all r h with full | ⟨_,_,keep⟩
    · obtain ⟨w,hw⟩ := vacant (xs := r :: xs) (ys := ys) (by rw [List.length_cons]; omega)
      exact False.elim (full _ hw)
    exact keep.noWin
  obtain ⟨w,hw⟩ := vacant (xs := xs) (ys := ys) (by omega)
  refine Safe.of_step (fun win => none _ hw (win_mono (fun _ h => .inr h) win)) (.inr ?_)
  intro r hr
  exact ⟨none _ hr,by rw [put_on]; exact all r hr⟩

def pool (x y : Cell) : List Cell := (List.finRange 125).filter fun z =>
  decide (z ∉ y :: x :: base ∧ z ∉ 112 :: 41 :: before)

def diagonal : List Cell → Nat
  | [] => 0
  | z :: zs => 2 ^ atPair z z ||| diagonal zs

private theorem off {r u : Cell} (diff : r ≠ u) (zs : List Cell) :
    (diagonal zs).testBit (atPair r u) = false := by
  induction zs with
  | nil => simp [diagonal]
  | cons z zs ih =>
    have a : atPair z z ≠ atPair r u := by
      unfold atPair
      intro eq
      apply diff
      apply Fin.ext
      omega
    simp [diagonal,Nat.testBit_or,Nat.testBit_two_pow,a,ih]

def enough (x y : Cell) (m : Nat) : Bool :=
  let z := raster (lineMask (pool x y)) (pool x y)
  (m ||| diagonal (pool x y)) &&& z == z

def stolen (x y : Cell) : Bool :=
  open EAttack.C in
  (raster (lineMask EAttack.C.pool) calmPool ||| raster (lineMask side1) danger1 |||
    raster (lineMask side2) danger2).testBit (atPair x y)

theorem finish (a : Answered x y m) (ok : enough x y m = true) (take : stolen x y = true)
    (ne : y ≠ x) (out : (112 : Cell) ∉ y :: x :: base) :
    Safe (On (y :: x :: base)) (On (41 :: before)) := by
  apply step (by simp [base,before])
  intro r hr
  by_cases eq : r = 112
  · subst r
    obtain ⟨v,w,k,s⟩ := EAttack.C.ordinary x y ne take
    have same : On (112 :: y :: x :: base) = On (y :: x :: 112 :: base) := by
      funext i
      simp [On,or_comm,or_assoc,or_left_comm]
    rw [same]
    exact .inr ⟨v,⟨w,k⟩,by rwa [put_on]⟩
  refine .inr ⟨112,⟨fun h => out ((List.mem_cons.mp h).resolve_left (Ne.symm eq)),by unfold On; decide⟩,?_⟩
  rw [put_on]
  apply step (by simp [base,before])
  intro u hu
  have mu : u ∈ pool x y := List.mem_filter.mpr ⟨in_board _,decide_eq_true
    ⟨fun t => hu.1 (List.mem_cons_of_mem r t),hu.2⟩⟩
  have mr : r ∈ pool x y := List.mem_filter.mpr ⟨in_board _,decide_eq_true
    ⟨hr.1,fun h => hr.2 ((List.mem_cons.mp h).resolve_left eq)⟩⟩
  have diff : r ≠ u := fun e => hu.1 (List.mem_cons.mpr (.inl e.symm))
  have yes : (raster (lineMask (pool x y)) (pool x y)).testBit (atPair r u) = true :=
    (raster_spec _ _ _ _).mpr ⟨mr,mu⟩
  simp only [enough,beq_iff_eq] at ok
  apply a
  rw [← ok,Nat.testBit_and,Nat.testBit_or,off diff] at yes
  simpa using (Bool.and_eq_true_iff.mp yes).1

end Cube5.Network.Pairs
#print axioms Cube5.Network.Pairs.finish

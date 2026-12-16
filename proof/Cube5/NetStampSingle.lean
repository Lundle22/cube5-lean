import Cube5.NetStamp
import Cube5.NetworkFinish

namespace Cube5.NetStamp.Single
open Packed Delay Network

def Report (xs ys : List Cell) (m : Nat) : Prop :=
  ∀ p : Cell, Bit m p → Answer (On (p :: xs)) (On ys)

variable {s e r m n : Nat} {xs ys : List Cell}

private theorem support {cs : List Stamp} (ok : test r cs s e = true) :
    lineMask (cells cs) = s := by
  induction cs generalizing s e with
  | nil =>
    simp only [test,Bool.and_eq_true,beq_iff_eq] at ok
    exact ok.1.symm
  | cons c cs ih =>
    simp only [test,Bool.and_eq_true,beq_iff_eq] at ok
    have sm := split_mask ok.1.1.2
    change lineMask (Packed.slots catalog c.word ++ cells cs) = s
    rw [or_mask,c.valid.2.1,ih ok.2,sm.1]

private theorem signal {p : Cell} (hit : Bit m p) (a v : Nat) :
    Independent (wires a a v 1 m) [p] := by
  have t : (wires a a v 1 m).bits p = 1 := by
    change (m >>> (1*p.val)) &&& (2^1 - 1) = 1
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
    cases k with
    | zero => simpa [Bit] using hit
    | succ z =>
      have a : (1 : Nat).testBit (z+1) = false := by
        rw [show (1 : Nat) = 2^0 by rfl,Nat.testBit_two_pow]
        simp
      simp [a]
  intro w
  refine ⟨if w p then 0 else 1,?_⟩
  intro i mem
  rw [List.mem_singleton.mp mem,t]
  cases w p <;> decide

theorem certify (xs ys : List Cell) (z : Cell) (cs : List Stamp)
    (roots : List Cell) (s e r a v m : Nat)
    (ok : validate xs ys z cs (wires a a v 1 m) roots s e r = true ∧
      (s ||| lineMask roots) &&& m = m) : Report xs ys m := by
  intro p hp
  apply verify xs ys z cs (wires a a v 1 m) roots s e r ok.1 [p] _ (signal hp a v)
  have h := ok.1
  simp only [validate,Bool.and_eq_true] at h
  have hit : (s ||| lineMask roots).testBit p.val = true := by
    have val := congrArg (fun k : Nat => k.testBit p.val) ok.2
    simp only [Nat.testBit_and,show m.testBit p.val = true from hp,Bool.and_true] at val
    exact val
  change [p] ⊆ cells cs ++ roots
  intro i hi
  rw [List.mem_singleton.mp hi,← lineMask_spec,or_mask,support h.1.2]
  exact hit

theorem combine (u : Report xs ys m) (v : Report xs ys n) : Report xs ys (m ||| n) := by
  intro p hp
  rw [Bit,Nat.testBit_or,Bool.or_eq_true] at hp
  exact hp.elim (u _) (v _)

theorem safe (r : Report xs ys m) (h : xs.length + ys.length < 124)
    (test : m ||| lineMask xs ||| lineMask ys = 2^125-1) : Safe (On xs) (On ys) := by
  have openCell (as bs : List Cell) (few : as.length + bs.length < 125) :
      ∃ w, Free (On as) (On bs) w := by
    apply Classical.byContradiction
    intro no
    have inc : List.finRange 125 ⊆ as ++ bs := by
      intro i _
      by_cases t : i ∈ as
      · exact List.mem_append_left _ t
      exact List.mem_append_right _ (Classical.byContradiction (fun e => no ⟨i,t,e⟩))
    have lim := cover_length (l := List.finRange 125) (by decide +kernel) inc
    simp only [List.length_finRange,List.length_append] at lim
    omega
  have step (p) (free : Free (On xs) (On ys) p) :
      ¬ Win (Put (On xs) p) ∧ Answer (Put (On xs) p) (On ys) := by
    have ok : (m ||| lineMask xs ||| lineMask ys).testBit p.val = true := by
      rw [test,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true p.isLt
    simp only [Nat.testBit_or,Bool.or_eq_true,lineMask_spec] at ok
    rw [put_on]
    have a := r p ((ok.resolve_right free.2).resolve_right free.1)
    refine ⟨?_,a⟩
    rcases a with full | ⟨_,_,can⟩
    · obtain ⟨w,hw⟩ := openCell (p :: xs) ys (by simp; omega)
      exact False.elim (full w hw)
    exact can.noWin
  obtain ⟨w,hw⟩ := openCell xs ys (by omega)
  exact Safe.of_step (fun win => (step w hw).1 (win_mono (fun _ t => .inr t) win)) (.inr step)

end Cube5.NetStamp.Single
#print axioms Cube5.NetStamp.Single.certify
#print axioms Cube5.NetStamp.Single.safe

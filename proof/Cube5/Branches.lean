import Cube5.Tile
import Cube5.Delay

namespace Cube5.Packed

/-- The attacker may play any indicated cell. The response must handle
    every future continuation, even when other cells have different replies. -/
def Branches (xs ys : List Cell) (mask : Nat) : Prop :=
  ∀ p : Cell, Bit mask p →
    ∃ q : Cell, q ∉ p :: xs ∧ q ∉ ys ∧ Safe (On (p :: xs)) (On (q :: ys))

theorem one {xs ys : List Cell} (p q : Cell) (legal : q ∉ p :: xs ∧ q ∉ ys)
    (cont : Safe (On (p :: xs)) (On (q :: ys))) : Branches xs ys (2^p.val) := by
  intro r hr
  rw [Bit, Nat.testBit_two_pow, decide_eq_true_eq] at hr
  have eq : p = r := Fin.ext hr
  subst r
  exact ⟨q, legal.1, legal.2, cont⟩

theorem merge {xs ys : List Cell} {a b : Nat}
    (first : Branches xs ys a) (second : Branches xs ys b) :
    Branches xs ys (a ||| b) := by
  intro p hp
  rw [Bit, Nat.testBit_or, Bool.or_eq_true] at hp
  exact hp.elim (first p) (second p)

theorem finish {xs ys : List Cell} {m : Nat} (all : Branches xs ys m)
    (check : m ||| lineMask xs ||| lineMask ys = 2^125 - 1)
    (live : ∃ p ∈ List.finRange 125, Bit m p) : Safe (On xs) (On ys) := by
  obtain ⟨p, _, hp⟩ := live
  obtain ⟨_, _, _, cont⟩ := all p hp
  have clear : ¬ Win (On xs) := by
    exact fun h => cont.noWin (win_mono (fun _ hi => List.mem_cons_of_mem p hi) h)
  apply Safe.of_step clear
  right
  intro x hx
  have bit : (m ||| lineMask xs ||| lineMask ys).testBit x.val = true := by
    rw [check, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true x.isLt
  simp only [Nat.testBit_or, Bool.or_eq_true, lineMask_spec] at bit
  obtain ⟨q, fresh, empty, sub⟩ :=
    all x ((bit.resolve_right hx.2).resolve_right hx.1)
  rw [put_on]
  exact ⟨sub.noWin, .inr ⟨q, ⟨fresh,empty⟩, by rw [put_on]; exact sub⟩⟩

theorem intervention {xs ys : List Cell} (q : Cell)
    (ok : q ∉ xs ∧ q ∉ ys) (branch : Safe (On xs) (On (q :: ys))) :
    Delay.Answer (On xs) (On ys) :=
  Or.inr ⟨q, ⟨ok.1, ok.2⟩, by rw [put_on]; exact branch⟩

end Cube5.Packed

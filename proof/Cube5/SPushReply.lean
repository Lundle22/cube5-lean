import Cube5.SPushFlex
import Cube5.SPushCutGraph

namespace Cube5.SPushReply
open SPush Delay Packed Outside

def Branch (xs ys : List Cell) (m : Nat) := ∀ p : Cell, m.testBit p.val = true →
    ¬ Win (On (p :: xs)) ∧ ∃ q, Free (On (p :: xs)) (On ys) q ∧
        Safe (On (p :: xs)) (Put (On ys) q)

theorem merge {xs ys : List Cell} {m n : Nat} (left : Branch xs ys m) (right : Branch xs ys n) :
        Branch xs ys (m ||| n) := by
    intro p hit
    rw [Nat.testBit_or, Bool.or_eq_true] at hit
    exact hit.elim (left p) (right p)

theorem respond {xs ys : List Cell} {bs : Recipe} (h : Receives xs ys bs)
    (clear : lineMask bs.flatten &&& lineMask xs = 0) : Branch xs ys (lineMask bs.flatten) := by
    intro p used
    have board : FitsBoard xs bs (p :: xs) := by
        constructor
        · intro i hi
          rcases List.mem_cons.mp hi with rfl | earlier
          · exact .inl ((lineMask_spec _ _).mp used)
          exact .inr earlier
        · intro b hb
          refine ⟨p, ?_⟩
          intro i hi cell
          have inside : i ∈ bs.flatten := List.mem_flatten.mpr ⟨b,hb,hi⟩
          exact (List.mem_cons.mp cell).resolve_right fun bad =>
              separate clear i ((lineMask_spec _ _).mpr inside) ((lineMask_spec _ _).mpr bad)
    obtain ⟨z,empty,free,safe⟩ := h _ board
    exact ⟨safe.noWin,z,⟨empty,free⟩,by rw [put_on]; exact safe⟩

theorem answer {xs ys : List Cell} (z : Cell) {m : Nat}
        (all : Branch xs (z :: ys) m) (fresh : z ∉ xs ∧ z ∉ ys)
        (complete : lineMask (xs ++ (z :: ys)) ||| m = 2^125 - 1) (clear : ¬ Win (On xs)) :
        Answer (On xs) (On ys) := by
    refine .inr ⟨z,fresh,?_⟩
    rw [put_on]
    apply Safe.of_step clear
    right
    intro p legal
    rw [put_on]
    have cover : (lineMask (xs ++ z :: ys) ||| m).testBit p.val = true := by
        rw [complete,Nat.testBit_two_pow_sub_one]
        exact decide_eq_true p.isLt
    rw [Nat.testBit_or, Bool.or_eq_true, lineMask_spec] at cover
    obtain ⟨nowin,carry⟩ := all p (cover.resolve_left fun bad => (List.mem_append.mp bad).elim legal.1 legal.2)
    exact ⟨nowin,.inr carry⟩

end Cube5.SPushReply

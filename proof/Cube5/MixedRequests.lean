import Cube5.MixedSwap
import Cube5.MixedOrbit

namespace Cube5.Mixed
open TriGrid Packed MixedOpen MixedOrbit
variable {m n : Nat} {p q : Cell}

/-- The table and two explicit lists have to cover every legal fifth cell.
    The first list contains reflected proofs and the second lists residual goals. -/
def coveredWith (m n : Nat) (p q : Cell) (fixes gaps : List Cell) : Bool :=
  decide (Eligible p q) && fixes.all (otherWay m n p q) &&
    (lineMask (p :: q :: (denied ++ (fixes ++ gaps))) ||| strip m p q |||
      (if n.testBit (index p q 0) then lineMask [91] else 0) == 2^125-1)

theorem reduceRow {fixes gaps : List Cell} (t : Table m) (backup : Extra n)
    (test : coveredWith m n p q fixes gaps = true)
    (rest : ∀ r ∈ gaps, response p q r) :
    FamilyOpen.Flexible (On [124,93,p,q]) Outside.other := by
  simp only [coveredWith,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
  apply supplement t backup test.1.1
  intro r fresh rp rq missing
  have bit : (lineMask (p :: q :: (denied ++ (fixes ++ gaps))) ||| strip m p q |||
      (if n.testBit (index p q 0) then lineMask [91] else 0)).testBit r.val = true := by
    rw [test.2,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true r.isLt
  simp only [Nat.testBit_or,Bool.or_eq_true,lineMask_spec,List.mem_cons,List.mem_append] at bit
  rcases bit with ((hp|hq|old|f|g)|direct)|extra
  · exact (rp hp).elim
  · exact (rq hq).elim
  · exact (fresh (by simpa only [denied,List.mem_cons] using old)).elim
  · exact alt t backup (List.all_eq_true.mp test.1.2 r f)
  · exact rest _ g
  · apply False.elim
    apply missing
    left
    rw [strip,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight] at direct
    simpa [index,r.isLt,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using direct
  · split at extra
    · rename_i yes
      rw [lineMask_spec,List.mem_singleton] at extra
      exact (missing (.inr ⟨extra,yes⟩)).elim
    · simp at extra

abbrev Request := (Cell × Cell) × List Cell × List Cell

def matchesRows (m n : Nat) (e : Request) :=
  coveredWith m n e.1.1 e.1.2 e.2.1 e.2.2

def Supply (work : List Request) : Prop :=
  ∀ e ∈ work, Defended e.1 ∨ ∀ r ∈ e.2.2, response e.1.1 e.1.2 r

theorem closeRows {work : List Request} {pairs : List (Cell × Cell)}
    (t : Table m) (backup : Extra n)
    (list : work.map Prod.fst = pairs) (tested : work.all (matchesRows m n) = true)
    (rest : Supply work) : ∀ e ∈ pairs, Defended e := by
  intro e entry
  rw [← list] at entry
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp entry
  rcases rest x hx with completed | gaps
  · exact completed
  exact reduceRow (p := x.1.1) (q := x.1.2) (gaps := x.2.2) (fixes := x.2.1)
    t backup (List.all_eq_true.mp tested x hx) gaps

end Cube5.Mixed

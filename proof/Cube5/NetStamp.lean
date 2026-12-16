import Cube5.NetStampCore

namespace Cube5.NetStamp
open Packed Network
variable {g : Wiring} {s e m r : Nat} {p : Cell}

theorem unique_of {xs : List Cell} (h : xs.Nodup) : unique xs = true := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.nodup_cons] at h
    rw [unique, Bool.and_eq_true]
    have off : (lineMask ps).testBit p.val = false :=
      Bool.eq_false_iff.mpr (fun t => h.1 ((lineMask_spec _ _).mp t))
    rw [off]
    exact ⟨rfl,ih h.2⟩

theorem or_mask (xs ys : List Cell) : lineMask (xs ++ ys) = lineMask xs ||| lineMask ys := by
  induction xs with
  | nil => simp [lineMask]
  | cons p ps ih => simp only [List.cons_append,lineMask,ih,Nat.or_assoc]

theorem or_matched (xs ys : Targets) : matched (xs ++ ys) = matched xs ||| matched ys := by
  induction xs with
  | nil => simp [matched]
  | cons p ps ih => simp only [List.cons_append,matched,ih,Nat.or_assoc]

theorem split_mask {x y : Nat} (h : x &&& y = y) : y ||| (x ^^^ y) = x ∧
    y &&& (x ^^^ y) = 0 := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro k <;>
    have eq := congrArg (fun n : Nat => n.testBit k) h <;>
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] at eq ⊢ <;>
    revert eq <;> cases x.testBit k <;> cases y.testBit k <;> simp

def payload (cs : List Stamp) := cs.map Stamp.word
def cells (cs : List Stamp) := (payload cs).flatMap (Packed.slots catalog)

def test (r : Nat) : List Stamp → Nat → Nat → Bool
  | [], s, e => s == 0 && e == 0
  | c :: cs, s, e => (c.footprint &&& r == c.useAt) &&
      (s &&& c.cells == c.cells) && (e &&& c.edge == c.edge) &&
      test r cs (s ^^^ c.cells) (e ^^^ c.edge)

theorem test_ok {cs : List Stamp} (ok : test r cs s e = true)
    (allow : ∀ p, Bit s p → Guard g r p) :
    (cells cs).Nodup ∧ lineMask (cells cs) = s ∧ matched (expanded g (payload cs)) = e := by
  induction cs generalizing s e with
  | nil =>
    simp only [test,Bool.and_eq_true,beq_iff_eq] at ok
    rw [ok.1,ok.2]
    exact ⟨.nil,rfl,rfl⟩
  | cons c cs ih =>
    simp only [test,Bool.and_eq_true,beq_iff_eq] at ok
    have sm := split_mask ok.1.1.2
    have em := split_mask ok.1.2
    have both (p : Cell) (h : Bit c.cells p ∨ Bit (s ^^^ c.cells) p) : Guard g r p := by
      apply allow p
      unfold Bit
      rw [← sm.1,Nat.testBit_or,Bool.or_eq_true]
      exact h
    obtain ⟨nd,mask,done⟩ := ih ok.2 (fun p h => both p (.inr h))
    obtain ⟨uniq,domain,covered,checked⟩ := c.valid
    change (Packed.slots catalog c.word ++ cells cs).Nodup ∧
      lineMask (Packed.slots catalog c.word ++ cells cs) = s ∧
      matched (((placed catalog c.word) ++ (payload cs).flatMap (placed catalog)).map
        (fun t => t ++ (t.map g.first ++ t.map g.second))) = e
    refine ⟨List.pairwise_append.mpr ⟨unique_sound uniq,nd,?_⟩,?_,?_⟩
    · intro i hi j hj eq
      subst j
      apply separate sm.2 i
      · rw [← domain]
        exact (lineMask_spec i _).mpr hi
      rw [← mask]
      exact (lineMask_spec i _).mpr hj
    · rw [or_mask,domain,mask,sm.1]
    · unfold expanded at done
      rw [List.map_append,or_matched,
        expand_list ok.1.1.1 checked (fun p h => both p (.inl h)),covered,done,em.1]

def validate (xs ys : List Cell) (z : Cell) (cs : List Stamp) (g : Wiring)
    (roots : List Cell) (s e r : Nat) : Bool :=
  let o := lineMask (z :: ys)
  let x := lineMask xs
  let m := s ||| lineMask roots
  unique roots && (s &&& lineMask roots == 0) &&
    !((lineMask ys).testBit z.val) && (m &&& x == 0) &&
    ((m ||| x) &&& o == 0) && (blocked (z :: ys) ||| e == 2^109-1) &&
    test r cs s e && walk g s m r 125

theorem verify (xs ys : List Cell) (z : Cell) (cs : List Stamp) (g : Wiring)
    (roots : List Cell) (s e r : Nat)
    (ok : validate xs ys z cs g roots s e r = true) :
    Responds xs ys g roots (payload cs) := by
  simp only [validate,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨u,apart⟩,fresh⟩,avoid⟩,free⟩,covered⟩,ready⟩,checked⟩ := ok
  have q (p : Cell) (h : Bit s p) := walk_at checked p.isLt h
  have reaches (p : Cell) (h : Bit s p) : Guard g r p := by
    have x := q p h
    unfold quick at x
    dsimp only at x
    split at x
    · rename_i eq
      have a := eq_of_beq eq
      have b := eq_of_beq (Bool.and_eq_true_iff.mp x).1
      intro k t _
      rwa [← a,b,and_self]
    · rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at x
      intro k _ hit
      have nz : byte r p ≠ 0 := by
        intro eq
        have half := x.1.1.2
        simp [eq] at half
      rw [hit.resolve_left nz]
      exact ⟨x.1.2,x.2⟩
  obtain ⟨nd,mask,placed⟩ := test_ok ready reaches
  have conc : lineMask (cells cs ++ roots) = s ||| lineMask roots := by rw [or_mask,mask]
  apply defend xs ys z (payload cs) g roots
  have shape : List.flatMap (Packed.slots catalog) (payload cs) = cells cs := rfl
  simp only [Network.check,shape,Bool.and_eq_true,beq_iff_eq]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,fresh⟩,by rwa [conc]⟩,by rwa [or_mask,conc]⟩,by rwa [placed]⟩
  · apply unique_of
    refine List.pairwise_append.mpr ⟨nd,unique_sound u,?_⟩
    intro i hi j hj eq
    subst j
    exact separate apart i (by rw [← mask]; exact (lineMask_spec i _).mpr hi)
      ((lineMask_spec i _).mpr hj)
  · apply List.all_eq_true.mpr
    intro p hp
    have check := q p (by rw [← mask]; exact (lineMask_spec p _).mpr hp)
    rw [← conc] at check
    exact (quick_ok check).1

end Cube5.NetStamp

#print axioms Cube5.NetStamp.verify

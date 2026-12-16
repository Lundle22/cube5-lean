import Cube5.NetStamp
namespace Cube5.NetStamp
open Packed Network FamilyLate
def digit (n p : Nat) := Nat.land (Nat.shiftRight n (Nat.mul 7 p)) 127
def field (w n p : Nat) := Nat.land (Nat.shiftRight n (Nat.mul w p)) (Nat.sub (Nat.pow 2 w) 1)
def bit (n p : Nat) := Nat.beq (Nat.land 1 (Nat.shiftRight n p)) 1
def tagN (i : Nat) := tag ⟨i%125,Nat.mod_lt _ (by decide)⟩

def keyed (a b l w n m r p : Nat) : Bool :=
  let x := digit a p
  let y := digit b p
  bif Nat.beq x 0 then Nat.beq y 0 && Nat.beq (field w n p) 0
  else
    Nat.ble x 125 && Nat.ble y 125 && Nat.ble 1 y &&
    bit m (Nat.sub x 1) && bit m (Nat.sub y 1) &&
    Nat.ble (Nat.succ (digit l (Nat.sub x 1))) (digit l p) && Nat.ble (Nat.succ (digit l (Nat.sub y 1))) (digit l p) &&
    Nat.beq (field w n p) (bif Nat.beq x y then field w n (Nat.sub x 1) else Nat.xor (field w n (Nat.sub x 1)) (field w n (Nat.sub y 1))) &&
    Nat.ble 1 (digit r p) && bit (tagN (Nat.sub x 1)) (Nat.sub (digit r p) 1) &&
    bit (tagN (Nat.sub y 1)) (Nat.sub (digit r p) 1)
def walkP (a b l w n s m r : Nat) : Nat → Bool
  | 0 => true
  | p+1 => (!bit s p || keyed a b l w n m r p) && walkP a b l w n s m r p


variable {a b l w n m r s : Nat}
theorem eqNat (x y : Nat) : Nat.beq x y = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.beq_eq,beq_iff_eq]

theorem bitEq (s p : Nat) : bit s p = s.testBit p := by
  rw [bit,eqNat]
  change ((1 &&& (s >>> p)) == 1) = ((1 &&& (s >>> p)) != 0)
  rw [Nat.one_and_eq_mod_two,Nat.mod_two_bne_zero]

private theorem ptr {p : Cell} (nz : digit a p.val ≠ 0) (small : digit a p.val ≤ 125) :
    (parent a p).val = digit a p.val - 1 := by
  unfold parent
  change (if digit a p.val == 0 then p else ⟨(digit a p.val - 1)%125, _⟩).val = _
  rw [if_neg (fun h => nz (eq_of_beq h))]
  exact Nat.mod_eq_of_lt (by omega)

private theorem key_ok {p : Cell} (h : keyed a b l w n m r p.val = true) :
    quick (wires a b l w n) m r p = true := by
  let x := digit a p.val
  let y := digit b p.val
  unfold keyed at h
  dsimp only at h
  unfold quick
  dsimp only [wires]
  by_cases zero : digit a p.val = 0
  · simp only [zero,Nat.beq_refl,cond_true,Bool.and_eq_true,Nat.beq_eq] at h
    have left : parent a p = p := by
      unfold parent
      exact if_pos (show digit a p.val == 0 from beq_iff_eq.mpr zero)
    have right : parent b p = p := by
      unfold parent
      exact if_pos (show digit b p.val == 0 from beq_iff_eq.mpr h.1)
    rw [left,right,if_pos (by simp)]
    simp only [beq_self_eq_true,Bool.true_and,beq_iff_eq]
    exact h.2
  have nope : Nat.beq (digit a p.val) 0 = false :=
    Bool.eq_false_iff.mpr (fun e => zero (Nat.eq_of_beq_eq_true e))
  simp only [nope,cond_false,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,bitEq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sa,sb⟩,pos⟩,ia⟩,ib⟩,la⟩,lb⟩,code⟩,free⟩,ta⟩,tb⟩ := h
  have ez := ptr zero sa
  have en := ptr (Nat.ne_of_gt pos) sb
  change (parent a p).val = Nat.sub (digit a p.val) 1 at ez
  change (parent b p).val = Nat.sub (digit b p.val) 1 at en
  rw [← ez] at ia la ta
  rw [← en] at ib lb tb
  have lessA : value 7 l (parent a p) < value 7 l p := la
  have lessB : value 7 l (parent b p) < value 7 l p := lb
  have ne : p ≠ parent a p := fun e => (Nat.ne_of_lt lessA) (congrArg (value 7 l) e.symm)
  rw [if_neg (fun e => ne (eq_of_beq e))]
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq,decide_eq_true_eq]
  have same (c : Cell) : tagN c.val = tag c := by
    unfold tagN
    exact congrArg tag (Fin.ext (Nat.mod_eq_of_lt c.isLt))
  rw [same] at ta tb
  refine ⟨⟨⟨⟨⟨⟨⟨ia,ib⟩,lessA⟩,lessB⟩,?_⟩,?_⟩,ta⟩,tb⟩
  · have ex : (Nat.beq (digit a p.val) (digit b p.val) = true) ↔
        parent a p = parent b p := by
      rw [Nat.beq_eq,Fin.ext_iff,ez,en]
      change _ ↔ digit a p.val - 1 = digit b p.val - 1
      omega
    by_cases eq : parent a p = parent b p
    · rw [ex.mpr eq,cond_true,← ez] at code
      rw [if_pos eq]
      exact code
    · have diff := Bool.eq_false_iff.mpr (fun t => eq (ex.mp t))
      rw [diff,cond_false,← ez,← en] at code
      rw [if_neg eq]
      exact code
  · exact Nat.ne_of_gt free

theorem walkP_ok {i : Nat} (small : i ≤ 125) (h : walkP a b l w n s m r i = true) :
    walk (wires a b l w n) s m r i = true := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walkP,Bool.and_eq_true,Bool.or_eq_true,bitEq] at h
    rw [walk,Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨?_,ih (by omega) h.2⟩
    rcases h.1 with out | yes
    · exact .inl out
    right
    apply key_ok
    have inside : i < 125 := by omega
    simpa only [Nat.mod_eq_of_lt inside] using yes

def fastTest (r : Nat) : List Stamp → Nat → Nat → Bool
  | [], s, e => Nat.beq s 0 && Nat.beq e 0
  | c :: cs, s, e => Nat.beq (Nat.land c.footprint r) c.useAt &&
      Nat.beq (Nat.land s c.cells) c.cells && Nat.beq (Nat.land e c.edge) c.edge &&
      fastTest r cs (Nat.xor s c.cells) (Nat.xor e c.edge)

theorem fastTest_eq (r : Nat) (cs : List Stamp) (s e : Nat) :
    fastTest r cs s e = test r cs s e := by
  induction cs generalizing s e with
  | nil => rw [fastTest,test,eqNat,eqNat]
  | cons c cs ih =>
    rw [fastTest,test,ih,eqNat,eqNat,eqNat]
    rfl

def faster (xs ys : List Cell) (z : Cell) (cs : List Stamp) (a b l w n : Nat)
    (roots : List Cell) (s e r : Nat) : Bool :=
  let o := lineMask (z :: ys)
  let x := lineMask xs
  let m := s ||| lineMask roots
  unique roots && (s &&& lineMask roots == 0) &&
    !((lineMask ys).testBit z.val) && (m &&& x == 0) &&
    ((m ||| x) &&& o == 0) && (blocked (z :: ys) ||| e == 2^109-1) &&
    fastTest r cs s e && walkP a b l w n s m r 125

theorem submit (xs ys : List Cell) (z : Cell) (cs : List Stamp) (a b l w n : Nat)
    (roots : List Cell) (s e r : Nat)
    (ok : faster xs ys z cs a b l w n roots s e r = true) :
    Responds xs ys (wires a b l w n) roots (payload cs) := by
  apply verify xs ys z cs (wires a b l w n) roots s e r
  simp only [faster,fastTest_eq,Bool.and_eq_true] at ok
  rw [validate]
  rw [Bool.and_eq_true]
  exact ⟨by simpa only [Bool.and_eq_true] using ok.1,walkP_ok (by decide) ok.2⟩

end Cube5.NetStamp
#print axioms Cube5.NetStamp.submit

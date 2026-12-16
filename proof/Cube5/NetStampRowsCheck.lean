import Cube5.NetStampRowsLinear
namespace Cube5.NetStamp.Rows
open Network Pairs Packed QuadMask TriGrid

def diagonal : Nat → Nat
  | 0 => 0
  | i+1 => (2 ^ (128*i+i)) ||| diagonal i

theorem diagonal_ok (i n : Nat) (h : i < n) : (diagonal n).testBit (128*i+i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [diagonal,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
    by_cases e : n = i
    · exact .inl (by rw [e])
    exact .inr (ih (by omega))

def checked (domain : Nat) (m : Plane) : Bool :=
  m.single &&& domain == m.single && m.down == tile m.single 128 7 &&
    (m.across ^^^ m.down) &&& diagonal 125 == 0 &&
    (m.across ^^^ (m.across <<< 1)) &&& tile (2^128-2) 128 7 == 0

theorem valid {m : Plane} {domain : Nat} (h : checked domain m = true) (r u : Cell) :
    (bitRow m r = true → domain.testBit r.val = true) ∧
    m.across.testBit (atPair r u) = bitRow m r ∧ m.down.testBit (atPair r u) = bitRow m u := by
  simp only [checked,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨inc,d⟩,diag⟩,rows⟩ := h
  have down (i j : Cell) : m.down.testBit (atPair i j) = bitRow m j := by
    rw [d,atPair,tile_spec _ _ _ _ _ (by omega) (by change i.val < 128; omega)]
    rfl
  have target : m.across.testBit (atPair r r) = bitRow m r := by
    have eq := congrArg (fun z : Nat => z.testBit (atPair r r)) diag
    dsimp only at eq
    rw [Nat.testBit_and,Nat.testBit_xor,down,diagonal_ok _ _ r.isLt,Bool.and_true] at eq
    simpa using eq
  have first (i : Nat) (hi : i < 128) :
      m.across.testBit (128*r.val+i) = m.across.testBit (128*r.val) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have eq := congrArg (fun z : Nat => z.testBit (128*r.val+i.succ)) rows
      dsimp only at eq
      have one : ((2^128-2 : Nat)).testBit i.succ = true := by
        have two : (2^128-2 : Nat) = ((2^127-1) <<< 1) := by decide
        rw [two,Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.testBit_two_pow_sub_one]
        simp; omega
      rw [Nat.testBit_and,Nat.testBit_xor,tile_spec _ _ _ _ _ hi (by change r.val < 128; omega),
        one,Bool.and_true,Nat.testBit_shiftLeft] at eq
      have pos : 1 ≤ 128*r.val+i.succ := by omega
      rw [decide_eq_true pos,Bool.true_and,show 128*r.val+i.succ-1 = 128*r.val+i by omega] at eq
      exact (show m.across.testBit (128*r.val+i.succ) = m.across.testBit (128*r.val+i)
        from by simpa using eq).trans (ih (by omega))
  refine ⟨?_,?_,down _ _⟩
  · intro x
    have eq := congrArg (fun z : Nat => z.testBit r.val) inc
    dsimp only at eq
    rw [Nat.testBit_and,show m.single.testBit r.val = true from x,Bool.true_and] at eq
    exact eq
  rw [← target,atPair,atPair,first _ (by omega),first _ (by omega)]

def encode : List Plane → Cell → Nat
  | [], _ => 0
  | m :: ms, p =>
    let n := 2^ms.length
    let lo := encode ms p
    let hi := if bitRow m p then lo ^^^ (2^n - 1) else lo
    (lo &&& (2^n - 1)) ||| (hi <<< n)

theorem realize {ms : List Plane} {f : Word} (h : Span ms f) :
    ∃ i < 2^ms.length, ∀ p, (encode ms p).testBit i = f p := by
  induction ms generalizing f with
  | nil => exact ⟨0,by decide,fun p => by simp [encode,h p]⟩
  | cons m ms ih =>
    obtain ⟨g,b,hg,rfl⟩ := h
    obtain ⟨i,hi,e⟩ := ih hg
    rw [List.length_cons,Nat.pow_succ]
    cases b
    · refine ⟨i,by omega,fun p => ?_⟩
      simp [encode,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one,hi,Nat.not_le.mpr hi,e,addIf]
    refine ⟨2^ms.length+i,by omega,fun p => ?_⟩
    have bound : 2^ms.length ≤ 2^ms.length+i := by omega
    cases c : bitRow m p <;> simp [encode,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one,Nat.testBit_xor,hi,bound,Nat.not_lt.mpr bound,Nat.add_sub_cancel_left,e,addIf,c]

end Cube5.NetStamp.Rows

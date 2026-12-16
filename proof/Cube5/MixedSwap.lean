import Cube5.MixedGaps

namespace Cube5.Mixed
open MixedOpen TriGrid Packed
abbrev flip := CubeMove.swapYZ.act
abbrev response (p q r : Cell) :=
  Delay.Answer (On [124,93,p,q,r]) (On [33,31,0,62])

theorem turn {p q r : Cell} (h : response (flip p) (flip q) (flip r)) :
    response p q r := by
  have iso : LineAutomorphism flip flip := CubeMove.swapYZ.symmetry
  have back {a b : Marks} (ok : Delay.Answer a b) :
      Delay.Answer (a ∘ flip) (b ∘ flip) := by
    rcases ok with no | ⟨z,free,safe⟩
    · exact .inl fun i hi => no (flip i) hi
    refine .inr ⟨flip z,?_,?_⟩
    · change Free a b (flip (flip z))
      rwa [iso.right]
    rw [iso.put,iso.right]
    exact safe.relabel iso
  have same (i x : Cell) : flip i = flip x ↔ i = x :=
    ⟨fun h => by simpa only [iso.left] using congrArg flip h,congrArg flip⟩
  have left : On [124,93,flip p,flip q,flip r] ∘ flip = On [124,93,p,q,r] := by
    funext i
    have e : flip i = 124 ↔ i = 124 := same i 124
    have d : flip i = 93 ↔ i = 93 := same i 93
    simp only [Function.comp_apply,On,List.mem_cons,List.not_mem_nil,e,d,same]
  have right : On [33,31,0,62] ∘ flip = On [33,31,0,62] := by
    funext i
    have a : flip i = 33 ↔ i = 33 := same i 33
    have b : flip i = 31 ↔ i = 31 := same i 31
    have c : flip i = 0 ↔ i = 0 := same i 0
    have d : flip i = 62 ↔ i = 62 := same i 62
    simp only [Function.comp_apply,On,List.mem_cons,List.not_mem_nil,a,b,c,d]
  have ans := back h
  rw [left,right] at ans
  exact ans

theorem exchange {p q r : Cell} (h : response q p r) : response p q r := by
  unfold response at *
  rwa [show On [124,93,p,q,r] = On [124,93,q,p,r] by
    funext i; simp [On,or_assoc,or_comm,or_left_comm]]

variable {m n : Nat} {p q r : Cell}

def usable (m n : Nat) (p q r : Cell) : Bool :=
  decide (Eligible p q ∧ r ≠ p ∧ r ≠ q) &&
    (m.testBit (index p q r) || (decide (r = 91) && n.testBit (index p q 0)))

def otherView (m n : Nat) (p q r : Cell) : Bool :=
  usable m n (flip p) (flip q) (flip r) ||
    usable m n (flip q) (flip p) (flip r) || usable m n q p r

theorem viewAlt (t : Table m) (backup : Extra n) (passes : otherView m n p q r = true) :
    response p q r := by
  have useBit {i j k : Cell} (h : usable m n i j k = true) : response i j k := by
    simp only [usable,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    exact answer t backup h.1.1 h.1.2.1 h.1.2.2 h.2
  simp only [otherView,Bool.or_eq_true] at passes
  rcases passes with (yes|yes)|yes
  · exact turn (useBit yes)
  · exact turn (exchange (useBit yes))
  · exact exchange (useBit yes)

/-- O5 sees all three extra X marks. The same O4 works for every
    cyclic order, including the positions covered by the reflected table. -/
def alsoValid (m n : Nat) (p q r : Cell) : Bool :=
  usable m n p q r || otherView m n p q r

def otherWay (m n : Nat) (p q r : Cell) : Bool :=
  otherView m n p q r || alsoValid m n q r p || alsoValid m n r p q

theorem alt (t : Table m) (backup : Extra n) (passes : otherWay m n p q r = true) :
    response p q r := by
  have either {a b c : Cell} (h : alsoValid m n a b c = true) : response a b c := by
    rw [alsoValid,Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [usable,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
      exact answer t backup h.1.1 h.1.2.1 h.1.2.2 h.2
    exact viewAlt t backup h
  have rotate {a b c : Cell} (h : response b c a) : response a b c := by
    unfold response at *
    rwa [show On [124,93,a,b,c] = On [124,93,b,c,a] by
      funext i; simp [On,or_assoc,or_comm,or_left_comm]]
  simp only [otherWay,Bool.or_eq_true] at passes
  rcases passes with (yes|yes)|yes
  · exact viewAlt t backup yes
  · exact rotate (either yes)
  · exact rotate (rotate (either yes))

def strip (m : Nat) (p q : Cell) := (m >>> index p q 0) % 2^125

def testRow (m n : Nat) (p q : Cell) (fixes : List Cell) : Bool :=
  decide (Eligible p q) && fixes.all (otherWay m n p q) &&
    (lineMask (p :: q :: (denied ++ fixes)) ||| strip m p q |||
      (if n.testBit (index p q 0) then lineMask [91] else 0) == 2^125-1)

theorem row {fixes : List Cell} (t : Table m) (backup : Extra n)
    (test : testRow m n p q fixes = true) :
    FamilyOpen.Flexible (On [124,93,p,q]) Outside.other := by
  simp only [testRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
  apply supplement t backup test.1.1
  intro r fresh rp rq missing
  have bit : (lineMask (p :: q :: (denied ++ fixes)) ||| strip m p q |||
      (if n.testBit (index p q 0) then lineMask [91] else 0)).testBit r.val = true := by
    rw [test.2,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true r.isLt
  simp only [Nat.testBit_or,Bool.or_eq_true,lineMask_spec,List.mem_cons,List.mem_append] at bit
  rcases bit with ((hp|hq|old|f)|direct)|extra
  · exact (rp hp).elim
  · exact (rq hq).elim
  · exact (fresh (by simpa only [denied,List.mem_cons] using old)).elim
  · exact alt t backup (List.all_eq_true.mp test.1.2 r f)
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

def valid (m n : Nat) : List (Cell × Cell) → List (List Cell) → Bool
  | [],[] => true
  | (p,q)::xs,rs::zs => testRow m n p q rs && valid m n xs zs
  | _,_ => false

theorem allValid {pairs : List (Cell × Cell)} {patch : List (List Cell)}
    (t : Table m) (backup : Extra n) (ok : valid m n pairs patch = true) :
    ∀ e ∈ pairs, FamilyOpen.Flexible (On [124,93,e.1,e.2]) Outside.other := by
  induction pairs generalizing patch with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨p,q⟩ := x
    cases patch with
    | nil => simp [valid] at ok
    | cons rs zs =>
      rw [valid,Bool.and_eq_true] at ok
      intro e he
      rcases List.mem_cons.mp he with rfl | member
      · exact row t backup ok.1
      exact ih ok.2 e member

end Cube5.Mixed

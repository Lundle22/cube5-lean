import Cube5.EAttackFour
import Cube5.TriGrid

namespace Cube5.QuadMask
open EAttack Packed TriGrid
abbrev atPair (p q : Cell) : Nat := 128 * p.val + q.val

def clashes : List (List Cell) → Nat
  | [] => 0
  | a :: bs => raster (lineMask a) a ||| clashes bs

def grid (bs : List (List Cell)) : Nat :=
  let a := raster (lineMask bs.flatten) bs.flatten
  a ^^^ (a &&& clashes bs)

private theorem clash {p q : Cell} {bs : List (List Cell)}
    (ok : (clashes bs).testBit (atPair p q) ≠ true) :
    ∀ b ∈ bs, p ∈ b → q ∉ b := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    rw [ne_eq,clashes,Nat.testBit_or,Bool.or_eq_true,not_or,raster_spec] at ok
    intro b hb
    rcases List.mem_cons.mp hb with rfl | old
    · exact fun hp hq => ok.1 ⟨hp,hq⟩
    exact ih ok.2 b old

theorem inside {p q : Cell} {bs : List (List Cell)}
    (hit : (grid bs).testBit (atPair p q) = true) :
    p ∈ bs.flatten ∧ q ∈ bs.flatten ∧ ∀ b ∈ bs, p ∈ b → q ∉ b := by
  unfold grid at hit
  rw [Nat.testBit_xor,Nat.testBit_and] at hit
  have diff : ∀ x y : Bool, (x ^^ (x && y)) = true → x = true ∧ y ≠ true := by decide
  obtain ⟨m,c⟩ := diff _ _ hit
  obtain ⟨a,b⟩ := (raster_spec _ _ _ _).mp m
  exact ⟨a,b,clash c⟩

/-- A grid certifies all four-vertex cliques in the indicated graph. -/
def Cert (xs ys : List Cell) (m : Nat) := ∀ p q r u : Cell,
    m.testBit (atPair p q) = true → m.testBit (atPair r p) = true →
    m.testBit (atPair p u) = true → m.testBit (atPair r q) = true →
    m.testBit (atPair q u) = true → m.testBit (atPair r u) = true →
    ∃ z, z ∉ u :: r :: q :: p :: xs ∧ z ∉ ys ∧
      Safe (On (u :: r :: q :: p :: xs)) (On (z :: ys))

variable {xs ys : List Cell} {m n : Nat} {p q r u : Cell}

theorem lift {bs : List (List Cell)} (solved : Quad xs ys bs)
    (check : grid bs = m) : Cert xs ys m := by
  subst m
  intro p q r u pq pr pu qr qu ru
  obtain ⟨a,b,c⟩ := inside pq
  obtain ⟨d,e,f⟩ := inside ru
  refine solved _ _ _ _ ⟨⟨a,b,d,?_⟩,e,?_⟩
  · intro g h
    exact ⟨fun hp => ⟨c g h hp,fun hr => (inside pr).2.2 g h hr hp⟩,fun hq hr => (inside qr).2.2 g h hr hq⟩
  · intro g h hu
    exact ⟨fun hp => (inside pu).2.2 g h hp hu,
      fun hq => (inside qu).2.2 g h hq hu,fun hr => f g h hr hu⟩

def burst (v : Nat) : Nat → Nat
  | 0 => v &&& tile 1 128 7
  | k+1 =>
    let w := burst v k
    w ||| (w <<< 2^k)

private theorem burst_spec (v k i j : Nat) (size : i < 128) (limit : k ≤ 7) (low : j < 128) :
    (burst v k).testBit (128*i+j) = true ↔
      j < 2^k ∧ v.testBit (128*i) = true := by
  induction k generalizing i j with
  | zero =>
    rw [burst,Nat.testBit_and,Bool.and_eq_true]
    rw [tile_spec _ _ _ _ _ low size]
    have bit : (1 : Nat).testBit j = decide (0 = j) := by
      simpa only [Nat.pow_zero] using (Nat.testBit_two_pow : (2^0 : Nat).testBit j = decide (0 = j))
    rw [bit,decide_eq_true_eq]
    by_cases eq : j = 0
    · simp [eq]
    simp [Ne.symm eq,Nat.not_lt.mpr (Nat.pos_of_ne_zero eq)]
  | succ k ih =>
    rw [burst,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,ih i j size (by omega) low,Nat.pow_succ]
    have pos := Nat.two_pow_pos k
    by_cases h : 2^k ≤ j
    · have le : 2^k ≤ 128*i+j := by omega
      have sub : 128*i+j-2^k = 128*i+(j-2^k) := by omega
      rw [sub,ih i _ size (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le j (2^k)) low)]
      simp only [le,true_and,Nat.not_lt.mpr h,false_and,false_or]
      rw [show j - 2^k < 2^k ↔ j < 2^k * 2 by omega]
    · have gone : ¬ (2^k ≤ 128*i+j ∧ (burst v k).testBit (128*i+j-2^k) = true) := by
        rintro ⟨le,hit⟩
        have bound : 2^k ≤ 64 := Nat.pow_le_pow_right (by decide) (by omega : k ≤ 6)
        have eq : 128*i+j-2^k = 128*(i-1)+(128+j-2^k) := by omega
        rw [eq,ih _ _ (by omega) (by omega) (by omega : 128+j-2^k < 128)] at hit
        omega
      simp [gone,show j < 2^k by omega,show j < 2^k*2 by omega]

def both (m : Nat) (p : Cell) :=
  let rows := burst (m >>> p.val) 7
  let cols := tile (m >>> (128*p.val)) 128 7
  rows &&& cols

private theorem both_spec :
    (both m p).testBit (atPair r u) = true ↔
      m.testBit (atPair r p) = true ∧ m.testBit (atPair p u) = true := by
  have sz : r.val < 128 := by omega
  have lo : u.val < 128 := by omega
  rw [both,Nat.testBit_and,Bool.and_eq_true,atPair,burst_spec _ _ _ _ sz (by decide) lo,
    tile_spec _ _ _ _ _ lo sz,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  simp [atPair,lo,Nat.add_comm]

def slice (m : Nat) (p q : Cell) :=
  if m.testBit (atPair p q) then (m &&& both m p &&& both m q) else 0

def Covers (xs ys : List Cell) (p q : Cell) (n : Nat) := ∀ r u : Cell,
    n.testBit (atPair r u) = true → ∃ z, z ∉ u :: r :: q :: p :: xs ∧ z ∉ ys ∧
      Safe (On (u :: r :: q :: p :: xs)) (On (z :: ys))

theorem select (a : Cert xs ys m) (p q : Cell) : Covers xs ys p q (slice m p q) := by
  intro r u hit
  unfold slice at hit
  split at hit
  · rename_i yes
    rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,
      both_spec,both_spec] at hit
    exact a _ _ _ _ yes hit.1.2.1 hit.1.2.2 hit.2.1 hit.2.2 hit.1.1
  · simp at hit

theorem union (a : Covers xs ys p q m) (b : Covers xs ys p q n) :
    Covers xs ys p q (m ||| n) := by
  intro r u hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  exact hit.elim (a r u) (b r u)

theorem useSlice (a : Covers xs ys p q m) (r : Cell) :
    Branches (r :: q :: p :: xs) ys ((m >>> (128*r.val)) % 2^125) := by
  intro u h
  rw [Bit,Nat.testBit_mod_two_pow,Bool.and_eq_true,Nat.testBit_shiftRight] at h
  apply a r u
  simpa only [atPair,Nat.add_comm] using h.2

end Cube5.QuadMask

import Cube5.GridBits
namespace Cube5.TriGrid
open Packed

abbrev index (p q r : Cell) := 16384*p.val + 128*q.val + r.val

def stripes (w : Nat) : List Cell → Nat
  | [] => 0
  | a :: tail => ((2^w-1) <<< (w*a.val)) ||| stripes w tail

theorem stripes_spec (w : Nat) (xs : List Cell) (p : Cell) {i : Nat} (low : i < w) :
    (stripes w xs).testBit (w*p.val+i) = true ↔ p ∈ xs := by
  induction xs with
  | nil => simp [stripes]
  | cons a tail ih =>
    rw [stripes,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons,
      Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq,decide_eq_true_eq]
    apply or_congr_left
    constructor
    · rintro ⟨lo,hi⟩
      apply Fin.ext
      by_cases before : p.val < a.val
      · have b := Nat.mul_le_mul_left w before
        rw [Nat.mul_succ] at b
        omega
      by_cases after : a.val < p.val
      · have b := Nat.mul_le_mul_left w after
        rw [Nat.mul_succ] at b
        omega
      omega
    · rintro rfl
      omega

def tile (value w : Nat) : Nat → Nat
  | 0 => value
  | n+1 =>
    let a := tile value w n
    let h := w * 2^n
    (a % 2^h) ||| (a <<< h)

theorem tile_spec (v w n i j : Nat) (small : i < w) (bound : j < 2^n) :
    (tile v w n).testBit (w*j+i) = v.testBit i := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simp at bound; exact bound
    simp [this,tile]
  | succ n ih =>
    rw [tile,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    by_cases left : j < 2^n
    · have lt : w*j+i < w*2^n := by
        have m := Nat.mul_le_mul_left w left
        rw [Nat.mul_succ] at m
        omega
      simp [lt,Nat.not_le.mpr lt,ih j left]
    · have m := Nat.mul_le_mul_left w (Nat.le_of_not_gt left)
      have h : w*j+i ≥ w*2^n := by omega
      have eq : w*j+i-w*2^n = w*(j-2^n)+i := by rw [Nat.mul_sub]; omega
      have less : j - 2^n < 2^n := by rw [Nat.pow_succ] at bound; omega
      simp [h,Nat.not_lt.mpr h,eq,ih _ less]

def A (xs : List Cell) := stripes 16384 xs
def B (xs : List Cell) := tile (stripes 128 xs) 16384 7
def C (xs : List Cell) := tile (lineMask xs) 128 14

@[simp] theorem aspec (xs : List Cell) (p q r : Cell) :
    (A xs).testBit (index p q r) = true ↔ p ∈ xs := by
  rw [index,Nat.add_assoc]
  exact stripes_spec _ _ _ (by omega)
@[simp] theorem bspec (xs : List Cell) (p q r : Cell) :
    (B xs).testBit (index p q r) = true ↔ q ∈ xs := by
  rw [index,Nat.add_assoc,B,tile_spec _ _ _ _ _ (by omega) (by omega)]
  exact stripes_spec _ _ _ (by omega)
@[simp] theorem cspec (xs : List Cell) (p q r : Cell) :
    (C xs).testBit (index p q r) = true ↔ r ∈ xs := by
  have eq : index p q r = 128*(128*p.val+q.val)+r.val := by unfold index; omega
  rw [eq,C,tile_spec _ _ _ _ _ (by omega) (by omega),lineMask_spec]

def same (xs : List Cell) : Nat :=
  (A xs &&& (B xs ||| C xs)) ||| (B xs &&& C xs)

def collisions : List (List Cell) → Nat
  | [] => 0
  | b :: rest => same b ||| collisions rest

theorem avoid {p q r : Cell} {bags : List (List Cell)}
    (ok : (collisions bags).testBit (index p q r) ≠ true) :
    ∀ b ∈ bags, (p ∈ b → q ∉ b ∧ r ∉ b) ∧ (q ∈ b → r ∉ b) := by
  induction bags with
  | nil => simp
  | cons a bs ih =>
    rw [ne_eq,collisions,Nat.testBit_or,Bool.or_eq_true,not_or] at ok
    intro b hb
    rcases List.mem_cons.mp hb with rfl | old
    · have none := ok.1
      simp only [same,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,
        Bool.and_eq_true,aspec,bspec,cspec,not_or,not_and] at none
      exact none
    exact ih ok.2 b old

def mask (bags : List (List Cell)) :=
  let m := A bags.flatten &&& B bags.flatten &&& C bags.flatten
  m ^^^ (m &&& collisions bags)

theorem hit {bags : List (List Cell)} {p q r : Cell}
    (h : (mask bags).testBit (index p q r) = true) :
    p ∈ bags.flatten ∧ q ∈ bags.flatten ∧ r ∈ bags.flatten ∧
      ∀ b ∈ bags, (p ∈ b → q ∉ b ∧ r ∉ b) ∧ (q ∈ b → r ∉ b) := by
  unfold mask at h
  generalize he : A bags.flatten &&& B bags.flatten &&& C bags.flatten = m at h
  rw [Nat.testBit_xor,Nat.testBit_and] at h
  have ok : m.testBit (index p q r) = true ∧ (collisions bags).testBit (index p q r) ≠ true := by
    revert h
    generalize m.testBit (index p q r) = x
    generalize (collisions bags).testBit (index p q r) = y
    cases x <;> cases y <;> decide
  rw [← he,Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,aspec,bspec,cspec] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,avoid ok.2⟩
theorem clean {p q r : Cell} {bags : List (List Cell)}
    (ok : ∀ b ∈ bags, (p ∈ b → q ∉ b ∧ r ∉ b) ∧ (q ∈ b → r ∉ b)) :
    (collisions bags).testBit (index p q r) = false := by
  induction bags with
  | nil => simp [collisions]
  | cons a bags ih =>
    have first := ok a List.mem_cons_self
    have rest := ih (fun b hb => ok b (List.mem_cons_of_mem a hb))
    apply Bool.eq_false_iff.mpr
    simp only [ne_eq,collisions,rest,Bool.or_false,same,Nat.testBit_or,Nat.testBit_and,
      Bool.or_eq_true,Bool.and_eq_true,aspec,bspec,cspec,not_or,not_and]
    exact first

def singles := (List.finRange 125).map fun p => [p]
theorem distinct {p q r : Cell} (pq : q ≠ p) (pr : r ≠ p) (qr : r ≠ q) :
    (collisions singles).testBit (index p q r) = false := by
  apply clean
  intro b hb
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
  simp only [List.mem_singleton]
  exact ⟨by rintro rfl; exact ⟨pq,pr⟩,by rintro rfl; exact qr⟩

end Cube5.TriGrid

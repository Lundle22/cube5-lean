import Cube5.Branches

namespace Cube5.Packed

/-- Row p stores the column mask in its own 128-bit block. -/
def raster (cols : Nat) : List Cell → Nat
  | [] => 0
  | p :: ps => (cols <<< (128 * p.val)) ||| raster cols ps

private theorem high_clear (xs : List Cell) (n : Nat) (high : 125 ≤ n) :
    (lineMask xs).testBit n = false := by
  induction xs with
  | nil => simp [lineMask]
  | cons x xs ih =>
    have outside : x.val ≠ n := by omega
    simp [lineMask,Nat.testBit_or,Nat.testBit_two_pow,ih,outside]

private theorem row_spec (rs : List Cell) (z p r : Cell) :
    (lineMask rs <<< (128 * z.val)).testBit (128 * p.val + r.val) = true ↔
      p = z ∧ r ∈ rs := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨bound,bit⟩
    have same : p = z := by
      apply Fin.ext
      by_cases eq : p.val = z.val
      · exact eq
      have high : 125 ≤ 128 * p.val + r.val - 128 * z.val := by omega
      rw [high_clear _ _ high] at bit
      contradiction
    subst z
    rw [Nat.add_sub_cancel_left] at bit
    exact ⟨rfl,(lineMask_spec r rs).mp bit⟩
  · rintro ⟨rfl,member⟩
    rw [Nat.add_sub_cancel_left]
    exact ⟨by omega,(lineMask_spec r rs).mpr member⟩

theorem raster_spec (ps rs : List Cell) (p r : Cell) :
    (raster (lineMask rs) ps).testBit (128 * p.val + r.val) = true ↔
      p ∈ ps ∧ r ∈ rs := by
  induction ps with
  | nil => simp [raster]
  | cons z ps ih =>
    rw [raster,Nat.testBit_or,Bool.or_eq_true,row_spec,ih,List.mem_cons,or_and_right]

end Cube5.Packed


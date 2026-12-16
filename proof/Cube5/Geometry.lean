import Std

namespace Cube5

abbrev Cell := Fin 125
abbrev Marks := Cell → Prop

private abbrev Axis := Fin 5 → Fin 5

private def steps : List (Fin 5) := [0, 1, 2, 3, 4]
private def fixedAxes : List Axis := steps.map fun n _ => n
private def axes : List Axis := fixedAxes ++ [id, fun t => ⟨4 - t.val, by omega⟩]

private def traceLine (x y z : Axis) : List Cell :=
  steps.map fun t => ⟨(x t).val + 5 * (y t).val + 25 * (z t).val, by omega⟩

/-- Read the changing coordinate of greatest place value in ascending order.
    The cases below let z, y, or x be this coordinate, respectively.
    This excludes constant triples and reversed copies. -/
def lines : List (List Cell) :=
  (axes.flatMap fun x => axes.map fun y => traceLine x y id) ++
  (fixedAxes.flatMap fun z => axes.map fun x => traceLine x id z) ++
  (fixedAxes.flatMap fun z => fixedAxes.map fun y => traceLine id y z)

def Win (s : Marks) : Prop := ∃ l ∈ lines, ∀ p ∈ l, s p

theorem lines_length : lines.length = 109 := by decide +kernel

theorem center_count : (lines.filter fun l => l.contains 62).length = 13 := by
  decide +kernel

theorem line_cells : ∀ l ∈ lines, l.length = 5 ∧ l.Nodup := by
  decide +kernel

theorem singleton_no_win (p : Cell) : ¬ Win (fun q => q = p) := by
  rintro ⟨l, hl, h⟩
  obtain ⟨len, nd⟩ := line_cells l hl
  match l with
  | [] | [_] => simp at len
  | a :: b :: tail =>
    have eq := (h a (by simp)).trans (h b (by simp)).symm
    exact (List.nodup_cons.mp nd).1 (by simp [eq])

theorem win_mono {a b : Marks} (sub : ∀ i, a i → b i) (h : Win a) : Win b := by
  obtain ⟨l, hl, ha⟩ := h
  exact ⟨l, hl, fun i hi => sub i (ha i hi)⟩

/-- Bit i records whether cell i is on the line. -/
def lineMask : List Cell → Nat
  | [] => 0
  | p :: rest => 2 ^ p.val ||| lineMask rest

theorem lineMask_spec (p : Cell) (l : List Cell) :
    (lineMask l).testBit p.val = true ↔ p ∈ l := by
  induction l with
  | nil => simp [lineMask]
  | cons q rest ih =>
    simp only [lineMask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons, Fin.val_inj]
    exact or_congr eq_comm Iff.rfl

-- A nonempty intersection must be a single power of two.
private def sparse (a b : List Cell) : Prop :=
  let n := lineMask a &&& lineMask b
  n = 0 ∨ ∃ p ∈ a, n = 2 ^ p.val

private instance (a b : List Cell) : Decidable (sparse a b) := by
  unfold sparse
  infer_instance

set_option maxHeartbeats 5000000 in
private theorem mask_pairs : lines.Pairwise sparse := by decide +kernel

private def atMostOne (l r : List Cell) : Prop :=
  ∀ {p q : Cell}, p ∈ l → p ∈ r → q ∈ l → q ∈ r → p = q

private theorem pairs : lines.Pairwise atMostOne := by
  apply mask_pairs.imp
  intro l r h p q pl pr ql qr
  have bit (x : Cell) (xl : x ∈ l) (xr : x ∈ r) :
      (lineMask l &&& lineMask r).testBit x.val = true := by
    rw [Nat.testBit_and, (lineMask_spec x l).mpr xl, (lineMask_spec x r).mpr xr]
    rfl
  have hp := bit p pl pr
  have hq := bit q ql qr
  rcases h with empty | ⟨_, _, single⟩
  · rw [empty] at hp
    simp at hp
  · rw [single, Nat.testBit_two_pow] at hp hq
    exact Fin.ext ((of_decide_eq_true hp).symm.trans (of_decide_eq_true hq))

theorem lines_nodup : lines.Nodup := by
  apply pairs.imp_of_mem
  intro l r hl _ ho eq
  subst r
  obtain ⟨len, nd⟩ := line_cells l hl
  match l with
  | [] | [_] => simp at len
  | a :: b :: tail =>
    have ha : a ∈ a :: b :: tail := by simp
    have hb : b ∈ a :: b :: tail := by simp
    exact (List.nodup_cons.mp nd).1 (by simp [ho ha ha hb hb])

theorem lines_intersect_at_most_once {l r : List Cell} (hl : l ∈ lines) (hr : r ∈ lines)
    (hne : l ≠ r) {p q : Cell} (pl : p ∈ l) (pr : p ∈ r) (ql : q ∈ l) (qr : q ∈ r) :
    p = q := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  have pair := List.pairwise_iff_getElem.mp pairs
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · exact pair i j hi hj h pl pr ql qr
  · exact absurd rfl hne
  · exact pair j i hj hi h pr pl qr ql

end Cube5

import Cube5.AxisNextClear
import Cube5.Twin
import Cube5.Outside
import Cube5.Reduction

namespace Cube5.AxisNext

open Delay

def choices : List Cell := [24,37,57]

/-- In the Twin branch the computational strategy tries 24, 37 and 57
    before any further choices. At X5 at most two can have been taken. -/
def PoolQuiet : Prop :=
  ∀ xs, CenterSet MainFour xs → 64 ∈ xs → 72 ∈ xs →
    xs.length = 5 → Quiet (On xs) MainFour →
    ∃ q ∈ choices, Free (On xs) MainFour q ∧ Safe (On xs) (Put MainFour q)

private def protect : List Cell := [62,64,72,24,37,57]

private theorem room : ∀ l ∈ lines, ∃ i ∈ l, ∃ j ∈ l,
    i ≠ j ∧ i ∉ protect ∧ j ∉ protect := by decide +kernel

private theorem no_counter : ∀ q ∈ choices, Quiet (Put MainFour q) (On []) := by
  intro q member
  simp only [choices, List.mem_cons, List.not_mem_nil, or_false] at member
  unfold MainFour
  rw [put_on]
  rcases member with rfl | rfl | rfl <;>
    exact Certificate.protected_quiet (by decide +kernel)

private theorem has_free {xs : List Cell} (size : xs.length = 6) (q : Cell) :
    ∃ p, Free (On xs) (Put MainFour q) p := by
  apply Classical.byContradiction
  intro full
  have bad : ∀ i ∈ List.finRange 125, i ∈ xs ++ [q,83,100,91,0] := by
    intro i _
    by_cases marked : i ∈ xs
    · exact List.mem_append_left _ marked
    have hit : Put MainFour q i := Classical.byContradiction (fun h => full ⟨i, marked, h⟩)
    exact List.mem_append_right xs (List.mem_cons.mpr hit)
  have low := cover_length (l := List.finRange 125) (by decide +kernel) bad
  simp [size] at low

/-- When X takes the sixth cell y, O may have made the forced block h
    first. Erase y from the threatening line without erasing any of the
    three candidate O moves. This lets the two O moves exchange order. -/
theorem delayed_of_pool (plan : PoolQuiet) {xs : List Cell} {h : Cell}
    (s : CenterSet MainFour xs) (a : 64 ∈ xs) (b : 72 ∈ xs)
    (size : xs.length = 6) (danger : Gap (On xs) MainFour h) :
    Twin.Defend (On xs) (Put MainFour h) := by
  obtain ⟨y, mem, avoid, legal, calm, same⟩ :=
    predecessorPool s.distinct (by omega) room s.apart s.clear danger
  have preserve {p : Cell} (hp : p ∈ protect) (marked : p ∈ xs) : p ∈ xs.erase y :=
    s.distinct.mem_erase_iff.mpr ⟨fun eq => avoid (eq ▸ hp), marked⟩
  have before : CenterSet MainFour (xs.erase y) :=
    ⟨s.distinct.erase y, preserve (by decide) s.center,
      fun i hi => s.apart i (List.mem_of_mem_erase hi),
      fun w => s.clear (win_mono (fun _ hi => List.mem_of_mem_erase hi) w)⟩
  obtain ⟨q, member, fq, next⟩ :=
    plan _ before (preserve (by decide) a) (preserve (by decide) b)
      (by rw [List.length_erase_of_mem mem, size]) calm
  have keep : y ≠ q := by
    rintro rfl
    exact avoid ((by decide : choices ⊆ protect) member)
  have placed : Free (On (xs.erase y)) (Put MainFour q) y :=
    ⟨legal.1, fun hit => hit.elim keep legal.2⟩
  have no : ¬ Win (Put MainFour q) :=
    fun w => (no_counter q member) y ⟨placed.2, by simp [On]⟩
      (win_mono (fun _ marked => Or.inr marked) w)
  have answer : Answer (On xs) (Put MainFour q) := by
    rw [← same]
    exact (next.step no placed).2
  by_cases eq : h = q
  · subst h
    obtain ⟨p, fp⟩ := has_free size q
    exact answer.resolve_left (fun full => full p fp)
  have gap : Gap (On xs) (Put MainFour q) h :=
    ⟨⟨danger.1.1, fun hit => hit.elim eq danger.1.2⟩, danger.2⟩
  have after := forced gap
    (fun r fr => no_counter q member r ⟨fr.2, by simp [On]⟩) answer
  have fresh : ¬ On xs q := by
    rw [← same]
    exact fun hit => hit.elim (Ne.symm keep) fq.1
  have swap : Put (Put MainFour h) q = Put (Put MainFour q) h :=
    funext fun _ => propext or_left_comm
  refine ⟨q, ⟨fresh, fun hit => hit.elim (Ne.symm eq) fq.2⟩, ?_⟩
  rw [swap]
  exact after

theorem twin_of_pool (plan : PoolQuiet) : Twin := by
  intro xs s a b
  constructor
  · intro len calm
    obtain ⟨q, _, reply⟩ := plan xs s a b len calm
    exact ⟨q, reply⟩
  · intro len h danger
    exact delayed_of_pool plan s a b len danger.1

theorem draw_of_quiet (main : QuietFive) (side : PoolQuiet)
    (other : QuietFour) (outside : Outside.Cases) : ∀ p, DrawAt p :=
  draw_of_remaining ⟨five main, twin_of_pool side, four other, Outside.asEnterCases outside⟩

end Cube5.AxisNext

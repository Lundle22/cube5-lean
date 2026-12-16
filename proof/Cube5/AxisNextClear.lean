import Cube5.AxisNext

namespace Cube5.AxisNext

open Delay

/-- Remove an unfixed attacker mark from the threatened line. No other
    threat survives the deletion, even one with the same winning point. -/
theorem predecessorPool {xs fixed : List Cell} {b : Marks} {h : Cell}
    (nd : xs.Nodup) (bound : xs.length ≤ 6) (keep : ∀ l ∈ lines, ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ i ∉ fixed ∧ j ∉ fixed)
    (apart : ∀ i ∈ xs, ¬ b i) (clear : ¬ Win (On xs)) (gap : Gap (On xs) b h) :
    ∃ y, y ∈ xs ∧ y ∉ fixed ∧ Free (On (xs.erase y)) b y ∧
      Quiet (On (xs.erase y)) b ∧ Put (On (xs.erase y)) y = On xs := by
  obtain ⟨l,hl,filled⟩ := gap.2
  have choice : ∃ y ∈ l, y ∉ h :: fixed := by
    obtain ⟨i,hi,j,hj,ne,mi,mj⟩ := keep l hl
    by_cases eq : i = h
    · exact ⟨j,hj,fun hit => (List.mem_cons.mp hit).elim (fun e => ne (eq.trans e.symm)) mj⟩
    · exact ⟨i,hi,fun hit => (List.mem_cons.mp hit).elim eq mi⟩
  obtain ⟨y,hy,available⟩ := choice
  have diff : y ≠ h := fun e => available (List.mem_cons.mpr (.inl e))
  have member : y ∈ xs := (filled y hy).resolve_left diff
  have miss : y ∉ xs.erase y := fun hit => (nd.mem_erase_iff.mp hit).1 rfl
  have exactBoard : Put (On (xs.erase y)) y = On xs := by
    funext j
    apply propext
    constructor
    · rintro (rfl | old)
      · exact member
      · exact (nd.mem_erase_iff.mp old).2
    · intro old
      by_cases eq : j = y
      · exact Or.inl eq
      · exact Or.inr (nd.mem_erase_iff.mpr ⟨eq,old⟩)
  refine ⟨y,member,fun hit => available (List.mem_cons_of_mem h hit),
    ⟨miss,apart y member⟩,?_,exactBoard⟩
  intro p hp win
  by_cases returnY : p = y
  · subst p
    rw [exactBoard] at win
    exact clear win
  have fresh : ¬ On xs p := fun hit => hp.1 (nd.mem_erase_iff.mpr ⟨returnY,hit⟩)
  have lift : Win (Put (On xs) p) := by
    apply win_mono _ win
    intro j e
    exact e.imp_right (fun m => (nd.mem_erase_iff.mp m).2)
  have eq := gap_unique (xs := xs) (fun _ e => e) bound fresh gap.1.1 lift gap.2 clear
  subst p
  obtain ⟨r,hr,after⟩ := win
  have distinct : l ≠ r := by
    rintro rfl
    exact (after y hy).elim diff miss
  have need : 9 ≤ (h :: xs).length := by
    apply two_lines_need_nine hl hr distinct
    · exact fun j hj => List.mem_cons.mpr (filled j hj)
    · exact fun j hj => List.mem_cons.mpr ((after j hj).imp_right
        (fun m => (nd.mem_erase_iff.mp m).2))
  rw [List.length_cons] at need
  omega


end Cube5.AxisNext

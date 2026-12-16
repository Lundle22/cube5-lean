import Cube5.Opening
import Cube5.Delay

namespace Cube5

/-- Two ways to enter the four-mark defense with O at 0, 91, 100 and z.
    On the alternate route X must have taken 83. On the delayed route
    the old O block is the sole gap of the four-mark reference after X5. -/
def Four (z : Cell) : Prop :=
  ∀ xs : List Cell, xs.Nodup → 62 ∈ xs → (z = 41 → 83 ∈ xs) →
    z ∉ xs → (∀ i ∈ xs, i ∉ [100, 91, 0]) →
    (xs.length = 4 → Quiet (On xs) (On [z, 100, 91, 0]) →
      Safe (On xs) (On [z, 100, 91, 0])) ∧
    (xs.length = 5 → ¬ Win (On xs) → ∀ h,
      Delay.SoleGap (On xs) (On [z, 100, 91, 0]) h →
      Safe (On xs) (Put (On [z, 100, 91, 0]) h))

namespace Four

private abbrev prior : List Cell := [100, 91, 0]

private theorem absent {i j : Cell} {xs : List Cell} :
    i ∉ j :: xs ↔ i ≠ j ∧ i ∉ xs := by
  simp only [List.mem_cons, not_or]

private theorem at_most_one {xs : List Cell} (p : Cell)
    (a : 83 ∉ xs) (b : 41 ∉ xs) :
    ¬ (83 ∈ p :: xs ∧ 41 ∈ p :: xs) := by
  rintro ⟨ha, hb⟩
  have hp := (List.mem_cons.mp ha).resolve_right a
  have hq := (List.mem_cons.mp hb).resolve_right b
  exact (by decide : (83 : Cell) ≠ 41) (hp.trans hq.symm)

private theorem choose (main : Four 83) (alt : Four 41) {xs : List Cell}
    (room : ¬ (83 ∈ xs ∧ 41 ∈ xs)) :
    ∃ z, (z = 83 ∨ z = 41) ∧ z ∉ xs ∧ z ∉ prior ∧ (z = 41 → 83 ∈ xs) ∧ Four z := by
  by_cases taken : 83 ∈ xs
  · exact ⟨41, .inr rfl, fun hit => room ⟨taken, hit⟩, by decide, fun _ => taken, alt⟩
  · exact ⟨83, .inl rfl, taken, by decide,
      fun eq => False.elim ((by decide : (83 : Cell) ≠ 41) eq), main⟩

/-- The four marks and their gap exactly cover the completed line. Since it
    passes through the center, it contains both alternatives or neither. -/
private theorem mirror {xs : List Cell} {h : Cell} (size : xs.length = 4)
    (center : 62 ∈ xs) (win : Win (Put (On xs) h)) :
    41 ∈ h :: xs ↔ 83 ∈ h :: xs := by
  rw [put_on] at win
  obtain ⟨l, hl, fill⟩ := win
  have same (i : Cell) : i ∈ h :: xs ↔ i ∈ l := by
    refine ⟨?_, fill i⟩
    intro hit
    by_cases member : i ∈ l
    · exact member
    have cover : ∀ j ∈ l, j ∈ (h :: xs).erase i := by
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact member hj
      exact (List.mem_erase_of_ne ne).mpr (fill j hj)
    have bound := cover_length (line_cells l hl).2 cover
    rw [(line_cells l hl).1, List.length_erase_of_mem hit, List.length_cons, size] at bound
    omega
  have property : ∀ r ∈ lines, 62 ∈ r → (41 ∈ r ↔ 83 ∈ r) := by decide +kernel
  rw [same 41, same 83]
  exact property l hl ((same 62).mp (List.mem_cons_of_mem h center))

private theorem sole {xs ys : List Cell} {h : Cell} (size : xs.length ≤ 6)
    (clear : ¬ Win (On xs)) (gap : Delay.Gap (On xs) (On ys) h) :
    Delay.SoleGap (On xs) (On ys) h := by
  refine ⟨gap, ?_⟩
  intro p other
  exact gap_unique (fun _ hit => hit) size other.1.1 gap.1.1 other.2 gap.2 clear

/-- The X4 threat made O block at h instead of taking either preference.
    The X5 move may steal 83, but cannot take both. -/
private theorem deferred (main : Four 83) (alt : Four 41) {xs : List Cell} {h : Cell}
    (size : xs.length = 4) (nd : xs.Nodup) (center : 62 ∈ xs)
    (apart : ∀ i ∈ xs, i ∉ prior) (gap : Delay.Gap (On xs) (On prior) h)
    (a : 83 ∉ h :: xs) (b : 41 ∉ h :: xs) :
    Safe (On xs) (On (h :: prior)) := by
  have clear : ¬ Win (On xs) := on_short (by omega)
  have quiet : Quiet (On xs) (On (h :: prior)) := by
    rw [← put_on]
    exact fun _ hp => (sole (by omega) clear gap).block hp
  apply Safe.of_step clear
  right
  intro p hp
  have now := quiet p hp
  rw [put_on] at now ⊢
  refine ⟨now, Or.inr ?_⟩
  obtain ⟨ah, ax⟩ := absent.mp a
  obtain ⟨bh, bx⟩ := absent.mp b
  obtain ⟨z, route, free, fresh, required, defend⟩ :=
    choose main alt (at_most_one p ax bx)
  have diff : z ≠ h := by rcases route with rfl | rfl; exact ah; exact bh
  refine ⟨z, ⟨free, absent.mpr ⟨diff, fresh⟩⟩, ?_⟩
  have swap : Put (On (h :: prior)) z = Put (On (z :: prior)) h := by
    funext i
    simp only [Put, On, List.mem_cons]
    exact propext or_left_comm
  rw [swap]
  have apart' : ∀ i ∈ p :: xs, i ∉ prior := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | old
    · exact fun hit => hp.2 (List.mem_cons_of_mem _ hit)
    · exact apart i old
  have next := defend (p :: xs) (List.nodup_cons.mpr ⟨hp.1, nd⟩)
    (List.mem_cons_of_mem _ center) required free apart'
  apply next.2 (by simp [size]) now h
  apply sole (by simp [size]) now
  refine ⟨⟨?_, absent.mpr ⟨Ne.symm diff, gap.1.2⟩⟩, ?_⟩
  · have ne : h ≠ p := fun eq => hp.2 (List.mem_cons.mpr (.inl eq.symm))
    exact absent.mpr ⟨ne, gap.1.1⟩
  · exact win_mono (fun _ hit => hit.imp_right (List.mem_cons_of_mem p)) gap.2

/-- Test the reference after the preferred fourth O mark. A gap still
    showing here is necessarily away from both 83 and 41. -/
private theorem respond (main : Four 83) (alt : Four 41) {xs : List Cell}
    (size : xs.length = 4) (nd : xs.Nodup) (center : 62 ∈ xs)
    (apart : ∀ i ∈ xs, i ∉ prior) (room : ¬ (83 ∈ xs ∧ 41 ∈ xs)) :
    ∃ q, q ∉ xs ∧ q ∉ prior ∧ Safe (On xs) (On (q :: prior)) := by
  obtain ⟨z, route, free, fresh, required, defend⟩ := choose main alt room
  by_cases danger : ∃ h, Delay.Gap (On xs) (On (z :: prior)) h
  · obtain ⟨h, gap⟩ := danger
    have rel := mirror size center gap.2
    obtain ⟨ne, off⟩ := absent.mp gap.1.2
    have avoid : z ∉ h :: xs := absent.mpr ⟨Ne.symm ne, free⟩
    have both : 83 ∉ h :: xs ∧ 41 ∉ h :: xs := by
      rcases route with rfl | rfl
      · exact ⟨avoid, fun hit => avoid (rel.mp hit)⟩
      · exact ⟨fun hit => avoid (rel.mpr hit), avoid⟩
    exact ⟨h, gap.1.1, off, deferred main alt size nd center apart
      ⟨⟨gap.1.1, off⟩, gap.2⟩ both.1 both.2⟩
  · exact ⟨z, free, fresh, (defend xs nd center required free apart).1 size
      (fun h legal win => danger ⟨h, legal, win⟩)⟩

end Four

/-- All X4 and deferred X5 histories in the reference orientation. -/
theorem three_of_four (main : Four 83) (alt : Four 41) : Three 91 100 83 41 := by
  intro x y nd hx hy
  apply short_step (by simp)
  intro u hu free
  have avoid : ∀ i ∈ [y, x, 62], i ∉ [0, 91, 100, 83, 41] := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact hy
    · exact hx
    · decide
  apply Four.respond main alt (xs := [u,y,x,62]) rfl (List.nodup_cons.mpr ⟨hu, nd⟩) (by simp)
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | old
    · exact free
    have sub : ∀ j ∈ Four.prior, j ∈ [0, 91, 100, 83, 41] := by decide
    exact fun h => avoid i old (sub i h)
  · exact Four.at_most_one u (fun h => avoid 83 h (by decide))
      (fun h => avoid 41 h (by decide))

end Cube5

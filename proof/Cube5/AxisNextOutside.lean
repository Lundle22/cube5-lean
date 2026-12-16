import Cube5.AxisNextClear
import Cube5.Outside

namespace Cube5.AxisNext

open Delay Enter Outside

/-- Each of the three families consists of quiet X4 boards, X to move.
    The O marks occupy the rest of the selected diagonal, sometimes
    supplemented by one mark on another diagonal. -/
def QuietStart (fixed : List Cell) (b : Marks) : Prop :=
  ∀ xs : List Cell, xs.length = 4 → xs.Nodup → fixed ⊆ xs →
    (∀ i ∈ xs, ¬ b i) → Quiet (On xs) b → Safe (On xs) b

structure OutsideFour : Prop where
  one : QuietStart [93] full
  twoInner : QuietStart [31,93] (Put base 33)
  mixed : QuietStart [124,93] (Put other 33)

private theorem quiet_erase {xs : List Cell} {b : Marks} (nd : xs.Nodup)
    (clear : ¬ Win (On xs)) (calm : Quiet (On xs) b) (y : Cell) :
    Quiet (On (xs.erase y)) b := by
  intro p hp wp
  by_cases old : p ∈ xs
  · apply clear
    apply win_mono _ wp
    rintro i (e | m)
    · exact e.symm ▸ old
    · exact (nd.mem_erase_iff.mp m).2
  · exact calm p ⟨old,hp.2⟩
      (win_mono (fun _ m => m.imp_right (fun i => (nd.mem_erase_iff.mp i).2)) wp)

private theorem find_quiet {xs fix : List Cell} {b : Marks}
    (nd : xs.Nodup) (len : xs.length = 5) (size : fix.length ≤ 3)
    (apart : ∀ i ∈ xs, ¬ b i) (clear : ¬ Win (On xs)) :
    ∃ y, y ∈ xs ∧ y ∉ fix ∧ Free (On (xs.erase y)) b y ∧
      Quiet (On (xs.erase y)) b ∧ Put (On (xs.erase y)) y = On xs := by
  by_cases hit : ∃ h, Gap (On xs) b h
  · obtain ⟨h,g⟩ := hit
    exact predecessor nd (by omega) size apart clear g
  have calm : Quiet (On xs) b := fun p hp wp => hit ⟨p,hp,wp⟩
  obtain ⟨y,member,diff⟩ : ∃ y ∈ xs, y ∉ fix := by
    apply Classical.byContradiction
    intro no
    have small := cover_length (xs := fix) nd
      (fun y hy => Classical.byContradiction (fun e => no ⟨y,hy,e⟩))
    omega
  refine ⟨y,member,diff,⟨fun m => (nd.mem_erase_iff.mp m).1 rfl, apart y member⟩,
    quiet_erase nd clear calm y, ?_⟩
  funext i
  apply propext
  constructor
  · rintro (rfl | old)
    · exact member
    · exact (nd.mem_erase_iff.mp old).2
  · intro hi
    by_cases eq : i = y
    · exact Or.inl eq
    · exact Or.inr (nd.mem_erase_iff.mpr ⟨eq,hi⟩)

private theorem advance {xs fix : List Cell} {b : Marks}
    (start : QuietStart fix b) (small : fix.length ≤ 3) (protectedO : Quiet b (On fix))
    (noWin : ¬ Win b) (len : xs.length = 5) (nd : xs.Nodup) (support : fix ⊆ xs)
    (apart : ∀ i ∈ xs, ¬ b i) (clear : ¬ Win (On xs)) : Hold (On xs) b := by
  obtain ⟨y,member,diff,legal,quiet,same⟩ := find_quiet nd len small apart clear
  have keep : fix ⊆ xs.erase y := by
    intro i hi
    exact nd.mem_erase_iff.mpr ⟨fun e => diff (e ▸ hi),support hi⟩
  have before := start (xs.erase y) (by rw [List.length_erase_of_mem member, len])
    (nd.erase y) keep (fun i hi => apart i (List.mem_of_mem_erase hi)) quiet
  have answer := (before.step noWin legal).2
  rw [same] at answer
  refine ⟨clear,answer,fun _ gap => forced gap ?_ answer⟩
  intro q fq
  exact protectedO q ⟨fq.2,fun e => fq.1 (support e)⟩

private theorem no_pair_win {xs : List Cell} {t : Cell}
    (len : xs.length = 3) (c : Clear xs) (either : t = 31 ∨ t = 124) :
    ¬ Win (On (t :: 93 :: xs)) := by
  rintro ⟨l,hl,fill⟩
  have all (p : Cell) (hp : p ∈ t :: 93 :: xs) : p ∈ l := by
    by_cases inside : p ∈ l
    · exact inside
    have shorter : l.length ≤ ((t :: 93 :: xs).erase p).length := by
      apply cover_length (line_cells _ hl).2
      intro k hk
      exact (List.mem_erase_of_ne (fun e : k = p => inside (e ▸ hk))).mpr (fill k hk)
    rw [List.length_erase_of_mem hp, (line_cells _ hl).1] at shorter
    simp [len] at shorter
  have test : ∀ r ∈ lines, 93 ∈ r → t ∈ r → 0 ∈ r := by
    rcases either with rfl | rfl <;> decide +kernel
  have impossible := fill 0 (test l hl (all 93 (by simp)) (all t (by simp)))
  rcases either with rfl | rfl <;> simp [On,c.2 0 (by decide)] at impossible

private theorem doubles {b : Marks} {t : Cell}
    (start : QuietStart [t,93] (Put b 33))
    (values : t = 31 ∨ t = 124) (protectedO : Quiet (Put b 33) (On [t,93]))
    (noWin : ¬ Win (Put b 33)) (apart : ∀ i, b i → i ∈ axis)
    (free : ¬ Put b 33 t ∧ ¬ Put b 33 93) : Double b t := by
  intro xs len c miss
  have outside : t ∉ xs := c.2 t (by rcases values with rfl | rfl <;> decide)
  have diff : t ≠ 93 := by rcases values with rfl | rfl <;> decide
  have nd : (t :: 93 :: xs).Nodup := by
    simp [diff,outside,c.1,c.2 93 (by decide)]
  refine advance start (by simp) protectedO noWin (by simp [len]) nd ?_ ?_
    (no_pair_win len c values)
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
    exact hi.imp_right Or.inl
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | old
    · exact free.1
    rcases List.mem_cons.mp old with rfl | hx
    · exact free.2
    exact fun e => e.elim (fun eq => miss (eq ▸ hx)) (fun z => c.2 i (apart i z) hx)

theorem outside_cases (cases : OutsideFour) : Outside.Cases := by
  refine ⟨?_,?_,?_⟩
  · intro xs len c clear
    have blocked : Quiet full (On [93]) := by
      unfold full base
      rw [put_on]
      exact Certificate.protected_quiet (by decide +kernel)
    have no : ¬ Win full := by unfold full base; rw [put_on]; exact on_short (by decide)
    have nd := List.nodup_cons.mpr (And.intro (c.2 93 (by decide)) c.1)
    refine advance cases.one (by decide) blocked no (by simp [len]) nd ?_ ?_ clear
    · intro i hi
      simp at hi
      simp [hi]
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hit
      · unfold full Put base On; decide
      intro b
      apply c.2 i _ hit
      simp [full,base,Put,On] at b
      rcases b with rfl | rfl | rfl | rfl <;> decide
  · apply doubles cases.twoInner (Or.inl rfl)
    · unfold base
      rw [put_on]
      exact Certificate.protected_quiet (by decide +kernel)
    · unfold base; rw [put_on]; exact on_short (by decide)
    · intro i e
      simp [base,On] at e
      rcases e with rfl | rfl | rfl <;> decide
    · unfold Put base On; decide
  · apply doubles cases.mixed (Or.inr rfl)
    · unfold other
      rw [put_on]
      exact Certificate.protected_quiet (by decide +kernel)
    · unfold other; rw [put_on]; exact on_short (by decide)
    · intro i e
      simp [other,On] at e
      rcases e with rfl | rfl | rfl <;> decide
    · unfold Put other On; decide

theorem outside (cases : OutsideFour) : OutsideDefense := Outside.defended (outside_cases cases)

end Cube5.AxisNext


import Cube5.Colors

namespace Cube5.ReducedHeat

open Delay

abbrev b : Marks := Put MainFour 64

/-- Pair the outer indices, pair the inner indices and give the middle
    index a partner fixed by the reflection of this line. -/
def mate (l : List Cell) (h : Cell) : Cell :=
  let i := l[0]?.getD 0
  let j := l[1]?.getD 0
  let k := l[3]?.getD 0
  let m := l[4]?.getD 0
  if h = i then m else if h = m then i else if h = j then k else if h = k then j
  else if i.val / 25 = m.val / 25 then i else j

/-- Keep the open triples whose two empty cells form one of the pairs. -/
def Keep (a : Marks) : Prop :=
  ∃ l ∈ lines, ∃ h ∈ l, ¬ a h ∧ ¬ a (mate l h) ∧
    (∀ i ∈ l, ¬ b i) ∧ ∀ i ∈ l, i = h ∨ i = mate l h ∨ a i

set_option maxHeartbeats 2000000 in
private theorem valid : ∀ l ∈ lines, ∀ h ∈ l,
    mate l h ∈ l ∧ mate l h ≠ h ∧ mate l h ≠ 62 := by
  decide +kernel

theorem predecessor {xs : List Cell} {p h : Cell} (s : CenterSet b xs)
    (size : xs.length = 5) (calm : Quiet (On xs) b) (free : Free (On xs) b p)
    (gap : Gap (On (p :: xs)) b h) :
    ∃ y ∈ p :: xs, y ≠ 62 ∧ CenterSet b ((p :: xs).erase y) ∧
      ((p :: xs).erase y).length = 5 ∧ Quiet (On ((p :: xs).erase y)) b ∧
      Keep (On ((p :: xs).erase y)) ∧ Free (On ((p :: xs).erase y)) b y ∧
      Put (On ((p :: xs).erase y)) y = On (p :: xs) := by
  have clear : ¬ Win (On (p :: xs)) := by
    rw [← put_on]
    exact calm p free
  have nd : (p :: xs).Nodup := List.nodup_cons.mpr ⟨free.1,s.distinct⟩
  have sep (i : Cell) (hi : i ∈ p :: xs) : ¬ b i := by
    rcases List.mem_cons.mp hi with rfl | old
    · exact free.2
    · exact s.apart i old
  obtain ⟨l,hl,fill⟩ := gap.2
  have inside : h ∈ l := by
    apply Classical.byContradiction
    intro miss
    exact clear ⟨l,hl,fun i hi => (fill i hi).resolve_left (fun e => miss (e ▸ hi))⟩
  let y := mate l h
  obtain ⟨yl,ne,away⟩ := valid l hl h inside
  have member : y ∈ p :: xs := (fill y yl).resolve_left ne
  have absent : y ∉ (p :: xs).erase y := fun hit => (nd.mem_erase_iff.mp hit).1 rfl
  have sub : CenterSet b ((p :: xs).erase y) :=
    ⟨nd.erase y, nd.mem_erase_iff.mpr ⟨Ne.symm away,List.mem_cons_of_mem p s.center⟩,
     fun i hi => sep _ (List.mem_of_mem_erase hi),
     fun w => clear (win_mono (fun _ hi => List.mem_of_mem_erase hi) w)⟩
  refine ⟨y,member,away,sub,by rw [List.length_erase_of_mem member]; simp [size],
    ?_,?_,⟨absent,sep y member⟩,?_⟩
  · intro q fq win
    by_cases same : q = y
    · subst q
      exact clear (win_mono (fun _ e => e.elim
        (fun eq => eq.symm ▸ member) List.mem_of_mem_erase) win)
    obtain ⟨r,hr,after⟩ := win
    have distinct : l ≠ r := by
      rintro rfl
      exact (after y yl).elim (Ne.symm same) absent
    have need : 9 ≤ (q :: h :: p :: xs).length := by
      apply two_lines_need_nine hl hr distinct
      · exact fun j hj => List.mem_cons_of_mem q (List.mem_cons.mpr (fill j hj))
      · exact fun j hj => List.mem_cons.mpr ((after j hj).imp_right
          (fun m => List.mem_cons_of_mem h (List.mem_of_mem_erase m)))
    simp [size] at need
  · refine ⟨l,hl,h,inside,fun m => gap.1.1 (List.mem_of_mem_erase m),absent,?_,?_⟩
    · intro i hi
      rcases fill i hi with rfl | e
      · exact gap.1.2
      · exact sep i e
    · intro i hi
      rcases fill i hi with e | m
      · exact Or.inl e
      right
      by_cases eq : i = y
      · exact Or.inl eq
      · exact Or.inr (nd.mem_erase_iff.mpr ⟨eq,m⟩)
  · rw [put_on]
    funext i
    exact propext (List.perm_cons_erase member).mem_iff.symm

end Cube5.ReducedHeat


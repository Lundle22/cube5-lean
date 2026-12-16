import Cube5.CenterTriangle
import Cube5.ReducedHeat
import Cube5.CenterEight

namespace Cube5.CenterTriangle
open Delay Orbit Exchange ReducedHeat

/-- A threat needs a separate row only if no legal deletion on its
    line leads to a row that the color rule already requires. -/
def Choice (l : List Cell) (h : Cell) (before : List Cell) : Prop :=
  ∃ y ∈ l, y ≠ h ∧ y ≠ 62 ∧ CenterEight.pick (extras [62] (before.erase y))

def rescue (a : Marks) : Prop :=
  ∃ l ∈ lines, ∃ h ∈ l, ¬ a h ∧ ¬ a (mate l h) ∧ (∀ i ∈ l, ¬ goal i) ∧
    (∀ i ∈ l, i = h ∨ i = mate l h ∨ a i) ∧
    ∃ zs : List Cell, zs.Nodup ∧ On zs = Put a (mate l h) ∧ ¬ Choice l h zs

def thin (xs : List Cell) : Prop :=
  Board [62] goal 4 xs ∧ (CenterEight.pick (extras [62] xs) ∨ rescue (On xs))

set_option maxHeartbeats 2000000 in
private theorem partners : ∀ l ∈ lines, ∀ h ∈ l,
    mate l h ∈ l ∧ mate l h ≠ h ∧ mate l h ≠ 62 := by
  decide +kernel

private theorem predecessor {xs : List Cell} {p h : Cell} (s : CenterSet goal xs)
    (size : xs.length = 5) (calm : Quiet (On xs) goal) (free : Free (On xs) goal p)
    (gap : Gap (On (p :: xs)) goal h) :
    ∃ y ∈ p :: xs, y ≠ 62 ∧ CenterSet goal ((p :: xs).erase y) ∧
      ((p :: xs).erase y).length = 5 ∧ Quiet (On ((p :: xs).erase y)) goal ∧
      (CenterEight.pick (extras [62] ((p :: xs).erase y)) ∨ rescue (On ((p :: xs).erase y))) ∧ Free (On ((p :: xs).erase y)) goal y ∧
      Put (On ((p :: xs).erase y)) y = On (p :: xs) := by
  have clear : ¬ Win (On (p :: xs)) := by
    rw [← put_on]
    exact calm p free
  have nd : (p :: xs).Nodup := List.nodup_cons.mpr ⟨free.1,s.distinct⟩
  have sep (i : Cell) (hi : i ∈ p :: xs) : ¬ goal i := by
    rcases List.mem_cons.mp hi with rfl | old
    · exact free.2
    · exact s.apart i old
  obtain ⟨l,hl,fill⟩ := gap.2
  have inside : h ∈ l := by
    apply Classical.byContradiction
    intro miss
    exact clear ⟨l,hl,fun i hi => (fill i hi).resolve_left (fun e => miss (e ▸ hi))⟩
  have choose : ∃ y ∈ l, y ≠ h ∧ y ≠ 62 ∧
      (CenterEight.pick (extras [62] ((p :: xs).erase y)) ∨
        (y = mate l h ∧ ¬ Choice l h (p :: xs))) := by
    by_cases works : Choice l h (p :: xs)
    · obtain ⟨y,yl,diff,away,ok⟩ := works
      exact ⟨y,yl,diff,away,.inl ok⟩
    obtain ⟨yl,ne,away⟩ := partners l hl h inside
    exact ⟨_,yl,ne,away,.inr ⟨rfl,works⟩⟩
  obtain ⟨y,yl,ne,away,why⟩ := choose
  have member : y ∈ p :: xs := (fill y yl).resolve_left ne
  have absent : y ∉ (p :: xs).erase y := fun hit => (nd.mem_erase_iff.mp hit).1 rfl
  have sub : CenterSet goal ((p :: xs).erase y) :=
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
  · rcases why with chosen | ⟨equal,notChosen⟩
    · exact .inl chosen
    right
    refine ⟨l,hl,h,inside,fun m => gap.1.1 (List.mem_of_mem_erase m),?_,?_,?_,
      p :: xs,nd,?_,notChosen⟩
    · rwa [← equal]
    · intro i hi
      rcases fill i hi with rfl | e
      · exact gap.1.2
      · exact sep i e
    · intro i hi
      rcases fill i hi with e | m
      · exact Or.inl e
      right
      by_cases eq : i = y
      · exact Or.inl (eq.trans equal)
      · exact Or.inr (nd.mem_erase_iff.mpr ⟨eq,m⟩)
    · rw [← equal,put_on]
      funext i
      exact propext (List.perm_cons_erase member).mem_iff
  · rw [put_on]
    funext i
    exact propext (List.perm_cons_erase member).mem_iff.symm

theorem full (plan : Reduced thin goal) : Main := by
  intro xs s size calm
  have base : Board [62] goal 4 xs := by
    refine ⟨size,s.distinct,?_,s.apart,calm⟩
    simpa using s.center
  refine Exchange.replay (pick := CenterEight.pick)
    (fun ys step yes => expand plan ys ⟨step,.inl yes⟩) base s.clear ?_ ?_
  · intro p hp no danger
    have gap : ∃ h, Gap (Put (On xs) p) goal h := by
      apply Classical.byContradiction
      intro none
      exact danger (fun i legal win => none ⟨i,legal,win⟩)
    obtain ⟨h,threat⟩ := gap
    rw [put_on] at threat ⊢
    obtain ⟨y,_,_,before,len,quiet,keep,legal,same⟩ := predecessor s size calm hp threat
    have entry : thin ((p :: xs).erase y) := by
      refine ⟨⟨len,before.distinct,?_,before.apart,quiet⟩,keep⟩
      simpa using before.center
    have reply := ((expand plan _ entry).step no legal).2
    rwa [same] at reply
  · intro p _
    have length := extra_length (by decide : ([62] : List Cell).Nodup) s.distinct base.required
    rw [size] at length
    exact CenterEight.design (p :: extras [62] xs) (by rw [List.length_cons]; simp at length; omega)

theorem reducedCenter (plan : Reduced thin goal) (normal : NormalPlan) (other : OtherPlan) :
    CenterDefense := by
  refine center_of_representatives ?_ normal other
  intro xs board _
  have clear : ¬ Win (On xs) := by
    have space : ∃ p, Free (On xs) goal p := by
      apply Classical.byContradiction
      intro none
      have all : ∀ i ∈ List.finRange 125, i ∈ xs ++ [0,24,33,91,104] := by
        intro i _
        by_cases used : i ∈ xs
        · exact List.mem_append_left _ used
        exact List.mem_append_right xs (Classical.byContradiction (fun e => none ⟨i,used,e⟩))
      have bound := cover_length (l := List.finRange 125) (by decide +kernel) all
      simp [board.1.size] at bound
    obtain ⟨i,hi⟩ := space
    exact fun w => board.1.quiet i hi (win_mono (fun _ h => .inr h) w)
  exact full plan xs ⟨board.1.distinct,board.1.required (by simp),board.1.apart,clear⟩
    board.1.size board.1.quiet

end Cube5.CenterTriangle

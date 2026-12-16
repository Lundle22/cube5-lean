import Cube5.Five
import Cube5.Certificate

namespace Cube5.AxisNext

open Delay

/-- Remove an unfixed attacker mark from the threatened line. No other
    threat survives the deletion, even one with the same winning point. -/
theorem predecessor {xs fixed : List Cell} {b : Marks} {h : Cell}
    (nd : xs.Nodup) (bound : xs.length ≤ 6) (keep : fixed.length ≤ 3)
    (apart : ∀ i ∈ xs, ¬ b i) (clear : ¬ Win (On xs)) (gap : Gap (On xs) b h) :
    ∃ y, y ∈ xs ∧ y ∉ fixed ∧ Free (On (xs.erase y)) b y ∧
      Quiet (On (xs.erase y)) b ∧ Put (On (xs.erase y)) y = On xs := by
  obtain ⟨l,hl,filled⟩ := gap.2
  have choice : ∃ y ∈ l, y ∉ h :: fixed := by
    apply Classical.byContradiction
    intro no
    have small := cover_length (l := l) (xs := h :: fixed) (line_cells _ hl).2
      (fun y hy => Classical.byContradiction (fun bad => no ⟨y,hy,bad⟩))
    rw [(line_cells _ hl).1,List.length_cons] at small
    omega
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

/-- If O cannot win now, a safe action must fill the threatened cell. -/
theorem forced {a b : Marks} {h : Cell} (gap : Gap a b h)
    (cantWin : ∀ q, Free a b q → ¬ Win (Put b q)) (ans : Answer a b) :
    Safe a (Put b h) := by
  rcases ans with full | ⟨q,fq,cont⟩
  · exact (full h gap.1).elim
  by_cases eq : h = q
  · rwa [eq]
  have legal : Free a (Put b q) h := ⟨gap.1.1, fun e => e.elim eq gap.1.2⟩
  exact ((cont.step (cantWin q fq) legal).1 gap.2).elim

theorem restore {a b : Marks} {y h : Cell} (safe : Safe a b) (legal : Free a b y)
    (noWin : ¬ Win b) (gap : Gap (Put a y) b h)
    (cantWin : ∀ q, Free (Put a y) b q → ¬ Win (Put b q)) :
    Safe (Put a y) (Put b h) :=
  forced gap cantWin (safe.step noWin legal).2

/-- Only the quiet entries in the main and alternate branches are needed.
    A legal ordering argument takes care of every forced block. -/
def QuietFive : Prop :=
  ∀ xs, CenterSet (Put MainFour 64) xs → xs.length = 5 →
    Quiet (On xs) (Put MainFour 64) → Safe (On xs) (Put MainFour 64)

abbrev alt : Marks := On [41,100,91,0]

def QuietFour : Prop :=
  ∀ xs, CenterSet alt xs → 83 ∈ xs → xs.length = 4 →
    Quiet (On xs) alt → Safe (On xs) alt

private theorem free_pass {a b : Marks} (can : Quiet b (On [])) :
    ∀ q, Free a b q → ¬ Win (Put b q) :=
  fun q fq => can q ⟨fq.2,by simp [On]⟩

private theorem mainQuiet : Quiet (Put MainFour 64) (On []) := by
  unfold MainFour
  rw [put_on]
  exact Certificate.protected_quiet (by decide +kernel)

private theorem altQuiet : Quiet alt (On []) :=
  Certificate.protected_quiet (by decide +kernel)

private theorem retain {xs : List Cell} {b : Marks} {y : Cell}
    (s : CenterSet b xs) (ne : 62 ≠ y) : CenterSet b (xs.erase y) :=
  ⟨s.distinct.erase y,s.distinct.mem_erase_iff.mpr ⟨ne,s.center⟩,
   fun i hi => s.apart i (List.mem_of_mem_erase hi),
   fun w => s.clear (win_mono (fun _ hi => List.mem_of_mem_erase hi) w)⟩

theorem five (quiet : QuietFive) : Five := by
  intro xs s
  refine ⟨quiet xs s, ?_⟩
  intro len h sole
  obtain ⟨y,member,avoid,legal,calm,same⟩ :=
    predecessor (fixed := [62]) s.distinct (by omega) (by decide) s.apart s.clear sole.1
  have sub := retain (y := y) s (fun e => avoid (by simp [e]))
  have before := quiet _ sub (by rw [List.length_erase_of_mem member, len]) calm
  have free : Free (On xs) (Put MainFour 64) h := sole.1.1
  have noWin : ¬ Win (Put MainFour 64) :=
    fun w => free_pass mainQuiet _ free (win_mono (fun _ e => Or.inr e) w)
  have answer := (before.step noWin legal).2
  rw [same] at answer
  exact forced sole.1 (free_pass mainQuiet) answer

theorem four (quiet : QuietFour) : Four 41 := by
  intro xs nd center stolen open41 apart
  have hit := stolen rfl
  have separate (i : Cell) (hi : i ∈ xs) : ¬ alt i := by
    intro old
    exact (List.mem_cons.mp old).elim (fun e => open41 (e ▸ hi)) (apart i hi)
  constructor
  · intro len calm
    exact quiet xs ⟨nd,center,separate,on_short (by omega)⟩ hit len calm
  intro len clear h sole
  have s : CenterSet alt xs := ⟨nd,center,separate,clear⟩
  obtain ⟨y,member,avoid,legal,calm,same⟩ :=
    predecessor (fixed := [62,83]) nd (by omega) (by decide) separate clear sole.1
  have sub := retain (y := y) s (fun e => avoid (by simp [e]))
  have still : 83 ∈ xs.erase y :=
    nd.mem_erase_iff.mpr ⟨fun e => avoid (by simp [e]),hit⟩
  have before := quiet _ sub still (by rw [List.length_erase_of_mem member,len]) calm
  have noWin : ¬ Win alt := on_short (by decide)
  have answer := (before.step noWin legal).2
  rw [same] at answer
  exact forced sole.1 (free_pass altQuiet) answer

end Cube5.AxisNext

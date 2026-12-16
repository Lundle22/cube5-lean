import Cube5.Orbit
namespace Cube5.Turn
open AxisNext Delay

/-- On quiet sets either orientation is allowed when neither cell has gone. -/
def Choice : Prop :=
  ∀ xs, CenterSet MainFour xs → xs.length = 5 → Quiet (On xs) MainFour →
    ¬ (64 ∈ xs ∧ 72 ∈ xs) → ∃ v, (v = 64 ∨ v = 72) ∧ Free (On xs) MainFour v ∧
      Safe (On xs) (Put MainFour v)

private theorem noCounter (v : Cell) (which : v = 64 ∨ v = 72) :
    Quiet (Put MainFour v) (On []) := by
  unfold MainFour
  rw [put_on]
  rcases which with rfl | rfl <;> exact Certificate.protected_quiet (by decide +kernel)

private theorem room {xs : List Cell} (len : xs.length = 6) (v : Cell) :
    ∃ p, Free (On xs) (Put MainFour v) p := by
  apply Classical.byContradiction
  intro no
  have all : ∀ i ∈ List.finRange 125, i ∈ xs ++ [v,83,100,91,0] := by
    intro i _
    by_cases sel : i ∈ xs
    · exact List.mem_append_left _ sel
    have h : Put MainFour v i := Classical.byContradiction (fun bad => no ⟨i,sel,bad⟩)
    exact List.mem_append_right xs (List.mem_cons.mpr h)
  have limit := cover_length (l := List.finRange 125) (by decide +kernel) all
  simp [len] at limit

/-- Remove a mark from the threat but never remove either candidate reply.
    The quiet strategy may choose its orientation after this deletion. -/
theorem recover (plan : Choice) (both : Twin) {xs : List Cell} {h : Cell}
    (s : CenterSet MainFour xs) (len : xs.length = 6) (danger : SoleGap (On xs) MainFour h) :
    Twin.Defend (On xs) (Put MainFour h) := by
  by_cases taken : 64 ∈ xs ∧ 72 ∈ xs
  · exact (both xs s taken.1 taken.2).2 len h danger
  obtain ⟨y,mem,avoid,legal,calm,same⟩ := predecessor (fixed := [62,64,72])
    s.distinct (by omega) (by decide) s.apart s.clear danger.1
  have before : CenterSet MainFour (xs.erase y) :=
    ⟨s.distinct.erase y, s.distinct.mem_erase_iff.mpr ⟨fun eq => avoid (by simp [eq]),s.center⟩,
     fun i hi => s.apart i (List.mem_of_mem_erase hi),
     fun w => s.clear (win_mono (fun _ hi => List.mem_of_mem_erase hi) w)⟩
  obtain ⟨v,which,fv,future⟩ := plan _ before (by rw [List.length_erase_of_mem mem,len]) calm
    (fun a => taken ⟨List.mem_of_mem_erase a.1,List.mem_of_mem_erase a.2⟩)
  have keep : y ≠ v := by
    rintro rfl
    apply avoid
    simp only [List.mem_cons]
    exact .inr (which.imp_right (fun e => .inl e))
  have placed : Free (On (xs.erase y)) (Put MainFour v) y :=
    ⟨legal.1,fun hit => hit.elim keep legal.2⟩
  have no : ¬ Win (Put MainFour v) :=
    fun w => (noCounter v which) y ⟨placed.2,by simp [On]⟩
      (win_mono (fun _ marked => Or.inr marked) w)
  have answer : Answer (On xs) (Put MainFour v) := by
    rw [← same]
    exact (future.step no placed).2
  by_cases eq : h = v
  · subst h
    obtain ⟨p,fp⟩ := room len v
    exact answer.resolve_left (fun full => full p fp)
  have gap : Gap (On xs) (Put MainFour v) h :=
    ⟨⟨danger.1.1.1,fun hit => hit.elim eq danger.1.1.2⟩,danger.1.2⟩
  have after := forced gap (fun r fr => noCounter v which r ⟨fr.2,by simp [On]⟩) answer
  have fresh : ¬ On xs v := by
    rw [← same]
    exact fun hit => hit.elim (Ne.symm keep) fv.1
  have swap : Put (Put MainFour h) v = Put (Put MainFour v) h :=
    funext fun _ => propext or_left_comm
  refine ⟨v,⟨fresh,fun hit => hit.elim (Ne.symm eq) fv.2⟩,?_⟩
  rwa [swap]

private theorem extend {xs : List Cell} {p : Cell} (s : CenterSet MainFour xs)
    (free : Free (On xs) MainFour p) (clear : ¬ Win (On (p :: xs))) :
    CenterSet MainFour (p :: xs) := by
  refine ⟨List.nodup_cons.mpr ⟨free.1,s.distinct⟩,List.mem_cons_of_mem p s.center,?_,clear⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl | old
  · exact free.2
  · exact s.apart i old

private theorem sole {xs : List Cell} {h : Cell} (s : CenterSet MainFour xs)
    (bound : xs.length ≤ 6) (g : Gap (On xs) MainFour h) : SoleGap (On xs) MainFour h :=
  ⟨g,fun _ other => gap_unique (fun _ hi => hi) bound other.1.1 g.1.1 other.2 g.2 s.clear⟩

theorem afterBlock (plan : Choice) (both : Twin) {xs : List Cell} {h : Cell}
    (s : CenterSet MainFour xs) (len : xs.length = 5) (g : SoleGap (On xs) MainFour h) :
    Safe (On xs) (Put MainFour h) := by
  apply Safe.of_step s.clear
  right
  intro p hp
  have clear := g.block hp
  rw [put_on] at clear ⊢
  have next := extend s (p := p) ⟨hp.1,fun k => hp.2 (.inr k)⟩ clear
  have old : Gap (On (p :: xs)) MainFour h := by
    have ne : h ≠ p := fun e => hp.2 (.inl e.symm)
    exact ⟨⟨fun hit => (List.mem_cons.mp hit).elim ne g.1.1.1,g.1.1.2⟩,
      win_mono (fun _ hit => hit.imp_right (List.mem_cons_of_mem p)) g.1.2⟩
  have size : (p :: xs).length = 6 := by simp [len]
  exact ⟨clear,.inr (recover plan both next size (sole next (by omega) old))⟩

theorem play (plan : Choice) (both : Twin) {xs : List Cell} (s : CenterSet MainFour xs)
    (len : xs.length = 5) : Twin.Defend (On xs) MainFour := by
  by_cases threat : ∃ h, Gap (On xs) MainFour h
  · obtain ⟨h,g⟩ := threat
    exact ⟨h,g.1,afterBlock plan both s len (sole s (by omega) g)⟩
  have quiet : Quiet (On xs) MainFour := fun p hp w => threat ⟨p,hp,w⟩
  by_cases taken : 64 ∈ xs ∧ 72 ∈ xs
  · exact (both xs s taken.1 taken.2).1 len quiet
  obtain ⟨v,_,rest⟩ := plan xs s len quiet taken
  exact ⟨v,rest⟩

theorem four (plan : Choice) (both : Twin) : Four 83 := by
  intro xs nd center _ fresh apart
  have disjoint : ∀ i ∈ xs, ¬ MainFour i :=
    fun i hi hit => (List.mem_cons.mp hit).elim (fun eq => fresh (eq ▸ hi)) (apart i hi)
  constructor
  · intro size quiet
    have clear : ¬ Win (On xs) := on_short (by omega)
    apply Safe.of_step clear
    right
    intro p hp
    have now := quiet p hp
    rw [put_on] at now ⊢
    have s : CenterSet MainFour xs := ⟨nd,center,disjoint,clear⟩
    exact ⟨now,.inr (play plan both (extend s hp now) (by simp [size]))⟩
  · intro size clear h gap
    exact afterBlock plan both ⟨nd,center,disjoint,clear⟩ size gap

end Cube5.Turn

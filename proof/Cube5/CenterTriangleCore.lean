import Cube5.Exchange

namespace Cube5.CenterTriangle
open Delay Orbit AxisNext

abbrev goal : Marks := On [0,24,33,91,104]

def Main : Prop := ∀ xs, CenterSet goal xs → xs.length = 5 → Quiet (On xs) goal →
  Safe (On xs) goal

def Triple (t : Cell) (xs : List Cell) : Prop :=
  ∃ l ∈ lines, (∀ i ∈ l, ¬ goal i) ∧ ∀ i ∈ xs, i = t ∨ i ∈ l

def Family (b : Marks) (t : Cell) (fixed xs : List Cell) : Prop :=
  Exchange.Board [t] b 3 xs ∧ (fixed ⊆ xs ∨ Triple t xs)

abbrev Backup (b : Marks) (t : Cell) (fixed : List Cell) :=
  Reduced (Family b t fixed) b

/-- The fifth O mark completes one template even when the preceding
    blocking move came first. -/
structure Route (b : Marks) (t : Cell) (fixed : List Cell) : Prop where
  goal_eq : Put b t = goal
  free : ¬ b t
  size : (t :: fixed).length ≤ 3
  plan : Backup b t fixed

private theorem protected_goal : Quiet goal (On []) :=
  Certificate.protected_quiet (by decide +kernel)

private theorem noGoal : ¬ Win goal :=
  fun w => protected_goal 62 ⟨by unfold goal On; decide,by simp [On]⟩
    (win_mono (fun _ e => .inr e) w)

private theorem noNew {b : Marks} (sub : ∀ i, b i → goal i) (p : Cell) :
    ¬ Win (Put b p) := by
  by_cases hit : goal p
  · exact fun w => noGoal (win_mono (fun _ e => e.elim (fun eq => eq.symm ▸ hit) (sub _)) w)
  · exact fun w => protected_goal p ⟨hit,by simp [On]⟩
      (win_mono (fun _ e => e.imp_right (sub _)) w)

variable {b : Marks} {t h p : Cell} {xs fixed : List Cell}

theorem Route.sub (r : Route b t fixed) (i : Cell) (m : b i) : goal i := by
  rw [← r.goal_eq]
  exact .inr m

theorem frame {a d : Marks} (s : CenterSet a xs) (apart : ∀ i ∈ xs, ¬ d i) :
    CenterSet d xs := ⟨s.distinct,s.center,apart,s.clear⟩

theorem extend (s : CenterSet b xs) (free : Free (On xs) b p)
    (clear : ¬ Win (On (p :: xs))) : CenterSet b (p :: xs) := by
  refine ⟨List.nodup_cons.mpr ⟨free.1,s.distinct⟩,List.mem_cons_of_mem _ s.center,?_,clear⟩
  intro i hi
  exact (List.mem_cons.mp hi).elim (fun e => e.symm ▸ free.2) (s.apart _)

theorem putSet (s : CenterSet b xs) (out : p ∉ xs) : CenterSet (Put b p) xs :=
  frame s (fun i hi m => m.elim (fun eq => out (eq ▸ hi)) (s.apart i hi))

theorem blocked (size : xs.length ≤ 6) (clear : ¬ Win (On xs)) (g : Gap (On xs) b h) :
    Quiet (On xs) (Put b h) := by
  intro p free win
  exact free.2 (.inl (gap_unique (xs := xs) (fun _ e => e) size free.1 g.1.1 win g.2 clear))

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
    Exchange.quiet_subset calm clear, ?_⟩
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

private theorem retained {xs anchor : List Cell} {y : Cell} (nd : xs.Nodup)
    (sub : anchor ⊆ xs) (avoid : y ∉ anchor) : anchor ⊆ xs.erase y :=
  fun _ hi => nd.mem_erase_iff.mpr ⟨fun e => avoid (e ▸ hi),sub hi⟩

/-- With six X marks, replay the block from a quiet five-mark predecessor. -/
private theorem main_block (main : Main) (s : CenterSet goal xs) (size : xs.length = 6)
    (g : Gap (On xs) goal h) : Safe (On xs) (Put goal h) := by
  obtain ⟨y,member,diff,legal,calm,same⟩ :=
    predecessor (fixed := [62]) s.distinct (by omega) (by decide) s.apart s.clear g
  have before : CenterSet goal (xs.erase y) := by
    refine ⟨s.distinct.erase y,s.distinct.mem_erase_iff.mpr ⟨?_,s.center⟩,
      fun i hi => s.apart i (List.mem_of_mem_erase hi),
      fun w => s.clear (win_mono (fun _ hi => List.mem_of_mem_erase hi) w)⟩
    exact fun e => diff (by simp [e])
  have safe := main _ before (by rw [List.length_erase_of_mem member,size]) calm
  have ans := (safe.step noGoal legal).2
  rw [same] at ans
  exact forced g (fun q _ => noNew (fun _ e => e) q) ans

private theorem stolen (r : Route b t fixed) (len : xs.length = 5)
    (nd : xs.Nodup) (apart : ∀ i ∈ xs, ¬ b i) (clear : ¬ Win (On xs))
    (hit : t ∈ xs) (keep : fixed ⊆ xs ∨ Triple t xs) : Answer (On xs) b := by
  obtain ⟨y,member,diff,legal,calm,same⟩ :=
    find_quiet nd len r.size apart clear
  have sub : [t] ⊆ xs.erase y := by
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact nd.mem_erase_iff.mpr ⟨fun e => diff (by simp [e]),hit⟩
  have before : Family b t fixed (xs.erase y) := by
    refine ⟨⟨by rw [List.length_erase_of_mem member,len]; rfl,nd.erase y,sub,
      fun i hi => apart i (List.mem_of_mem_erase hi),calm⟩,?_⟩
    rcases keep with inc | ⟨l,hl,openLine,covered⟩
    · exact .inl (retained nd inc (fun e => diff (List.mem_cons_of_mem _ e)))
    · exact .inr ⟨l,hl,openLine,fun i hi => covered _ (List.mem_of_mem_erase hi)⟩
  have safe := expand r.plan _ before
  have ans := (safe.step (fun w => noGoal (win_mono r.sub w)) legal).2
  rwa [same] at ans

/-- X steals the postponed cell at X6. Delete the one extraneous mark
    outside the threatened line and replay it at X6 instead. -/
private theorem late (r : Route b t fixed) (s : CenterSet b xs) (len : xs.length = 5)
    (g : Gap (On xs) b h) (legal : Free (On xs) (Put b h) t)
    (clear : ¬ Win (On (t :: xs))) : Answer (On (t :: xs)) (Put b h) := by
  have ne : t ≠ h := fun e => legal.2 (.inl e)
  obtain ⟨l,hl,fill⟩ := g.2
  have openLine (i : Cell) (hi : i ∈ l) : ¬ goal i := by
    rw [← r.goal_eq]
    intro old
    rcases old with e | m
    · subst i
      exact (fill t hi).elim ne legal.1
    exact (fill i hi).elim (fun e => g.1.2 (e ▸ m)) (fun e => s.apart i e m)
  have outside : ∃ y ∈ xs, y ∉ l := by
    apply Classical.byContradiction
    intro none
    have sub : xs ⊆ l := fun i m => Classical.byContradiction (fun e => none ⟨i,m,e⟩)
    exact s.clear ⟨l,hl,fun i hi => by
      by_cases inside : i ∈ xs
      · exact inside
      have small : xs.length ≤ (l.erase i).length :=
        cover_length s.distinct (fun j hj =>
          (List.mem_erase_of_ne (fun e : j = i => inside (e ▸ hj))).mpr (sub hj))
      rw [List.length_erase_of_mem hi,(line_cells l hl).1,len] at small
      contradiction⟩
  obtain ⟨y,mem,out⟩ := outside
  have sub (i : Cell) (hi : i ∈ l) : i ∈ h :: xs.erase y :=
    List.mem_cons.mpr ((fill i hi).imp_right fun old =>
      s.distinct.mem_erase_iff.mpr ⟨fun e => out (e ▸ hi),old⟩)
  have only (i : Cell) (hi : i ∈ xs.erase y) : i ∈ l := by
    apply Classical.byContradiction
    intro missing
    have small : l.length ≤ ((h :: xs.erase y).erase i).length :=
      cover_length (line_cells l hl).2 (fun j hj =>
        (List.mem_erase_of_ne (fun e : j = i => missing (e ▸ hj))).mpr (sub j hj))
    rw [List.length_erase_of_mem (List.mem_cons_of_mem h hi),List.length_cons,
      List.length_erase_of_mem mem,len,(line_cells l hl).1] at small
    contradiction
  let before := t :: xs.erase y
  have nd : before.Nodup := List.nodup_cons.mpr
    ⟨fun e => legal.1 (List.mem_of_mem_erase e),s.distinct.erase y⟩
  have inc : before ⊆ t :: xs :=
    fun _ hi => List.mem_cons.mpr ((List.mem_cons.mp hi).imp_right List.mem_of_mem_erase)
  have apart (i : Cell) (hi : i ∈ before) : ¬ b i :=
    (List.mem_cons.mp (inc hi)).elim (fun e => e.symm ▸ r.free) (s.apart _)
  have saved := stolen r (xs := before)
    (by simp [before,List.length_erase_of_mem mem,len]) nd apart
    (fun w => clear (win_mono (fun _ hi => inc hi) w)) List.mem_cons_self
    (.inr ⟨l,hl,openLine,fun i hi => (List.mem_cons.mp hi).imp_right (only i)⟩)
  have gap : Gap (On before) b h := by
    refine ⟨⟨fun e => ?_,g.1.2⟩,l,hl,?_⟩
    · exact (List.mem_cons.mp (inc e)).elim (Ne.symm ne) g.1.1
    · exact fun i hi => (List.mem_cons.mp (sub i hi)).imp_right (List.mem_cons_of_mem t)
  have played := forced gap (fun q _ => noNew r.sub q) saved
  have last : Free (On before) (Put b h) y := by
    refine ⟨fun e => (List.mem_cons.mp e).elim ?_ (fun m => (s.distinct.mem_erase_iff.mp m).1 rfl),
      fun e => e.elim (fun eq => g.1.1 (eq ▸ mem)) (s.apart y mem)⟩
    exact fun e => legal.1 (e ▸ mem)
  have replay := (played.step (noNew r.sub h) last).2
  have exactBoard : Put (On before) y = On (t :: xs) := by
    rw [put_on]
    funext i
    apply propext
    exact (List.Perm.trans (List.Perm.swap _ _ _) ((List.perm_cons_erase mem).symm.cons t)).mem_iff
  rwa [exactBoard] at replay

theorem addGap {z : Cell} (g : Gap (On xs) b h) (ph : p ≠ h) (zh : z ≠ h) :
    Gap (On (p :: xs)) (Put b z) h :=
  ⟨⟨fun m => (List.mem_cons.mp m).elim (Ne.symm ph) g.1.1,
      fun m => m.elim (Ne.symm zh) g.1.2⟩,
    win_mono (fun _ e => e.imp_right (List.mem_cons_of_mem p)) g.2⟩

theorem putSwitch (b : Marks) (h t : Cell) : Put (Put b h) t = Put (Put b t) h :=
  funext fun _ => propext or_left_comm

theorem after_gap (main : Main) (r : Route b t fixed) (xs : List Cell)
    (s : CenterSet b xs) (n : xs.length = 5) (held : fixed ⊆ xs)
    (h : Cell) (g : Gap (On xs) b h) : Safe (On xs) (Put b h) := by
  by_cases hit : t ∈ xs
  · exact forced g (fun q _ => noNew r.sub q)
      (stolen r n s.distinct s.apart s.clear hit (.inl held))
  have calm := blocked (by omega) s.clear g
  by_cases same : t = h
  · subst h
    have here := putSet s hit
    rw [r.goal_eq] at here calm ⊢
    exact main _ here n calm
  apply Safe.of_step s.clear
  right
  intro p free
  have clear := calm p free
  rw [put_on] at clear ⊢
  refine ⟨clear,?_⟩
  by_cases took : p = t
  · subst p
    exact late r s n g free clear
  have outside : t ∉ p :: xs := fun m => (List.mem_cons.mp m).elim (Ne.symm took) hit
  have here := putSet (extend s ⟨free.1,fun e => free.2 (.inr e)⟩ clear) outside
  have gap := addGap (p := p) g (fun e => free.2 (.inl e)) same
  refine .inr ⟨t,⟨outside,fun e => e.elim same r.free⟩,?_⟩
  rw [putSwitch,r.goal_eq]
  rw [r.goal_eq] at here gap
  exact main_block main here (by simp [n]) gap

theorem fourth (main : Main) (r : Route b t fixed) (xs : List Cell)
    (s : CenterSet b xs) (n : xs.length = 4) (held : fixed ⊆ xs)
    (quiet : Quiet (On xs) b) : Safe (On xs) b := by
  by_cases hit : t ∈ xs
  · exact expand r.plan xs ⟨⟨n,s.distinct,by simpa using hit,s.apart,quiet⟩,.inl held⟩
  apply Safe.of_step s.clear
  right
  intro p free
  have clear := quiet p free
  rw [put_on] at clear ⊢
  refine ⟨clear,?_⟩
  have now := extend s free clear
  have len : (p :: xs).length = 5 := by simp [n]
  have inc : fixed ⊆ p :: xs := fun _ e => List.mem_cons_of_mem _ (held e)
  by_cases danger : ∃ h, Gap (On (p :: xs)) b h
  · obtain ⟨h,g⟩ := danger
    exact .inr ⟨h,g.1,after_gap main r _ now len inc h g⟩
  by_cases took : t ∈ p :: xs
  · exact stolen r len now.distinct now.apart clear took (.inl inc)
  have here := putSet now took
  have calm : Quiet (On (p :: xs)) (Put b t) :=
    fun q hq win => danger ⟨q,⟨hq.1,fun m => hq.2 (.inr m)⟩,win⟩
  refine .inr ⟨t,⟨took,r.free⟩,?_⟩
  rw [r.goal_eq] at here calm ⊢
  exact main _ here len calm

end Cube5.CenterTriangle


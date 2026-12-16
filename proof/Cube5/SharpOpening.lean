import Cube5.CenterTriangleThin

namespace Cube5.CenterTriangle.Sharp
open Delay Orbit AxisNext

/-- Keep the exact three X marks from the opening. If X steals the
    fifth target, there is only one four-mark board to defend. -/
structure Strategy (b : Marks) (t : Cell) (fixed : List Cell) : Prop where
  goal_eq : Put b t = goal
  free : ¬ b t
  nd : (t :: fixed).Nodup
  size : fixed.length = 3
  start : Safe (On (t :: fixed)) b
  late : ∀ xs, CenterSet b xs → xs.length = 5 → fixed ⊆ xs →
    ∀ h, Gap (On xs) b h → Free (On xs) (Put b h) t →
      Answer (On (t :: xs)) (Put b h)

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

theorem Strategy.sub (r : Strategy b t fixed) (i : Cell) (m : b i) : goal i := by
  rw [← r.goal_eq]
  exact .inr m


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


theorem sameMarks {us vs : List Cell} (nd : us.Nodup)
    (eq : us.length = vs.length) (sub : us ⊆ vs) : On us = On vs := by
  funext i
  apply propext
  refine ⟨fun m => sub m, fun m => ?_⟩
  apply Classical.byContradiction
  intro outside
  have short : us.length ≤ (vs.erase i).length :=
    cover_length nd (fun j hj =>
      (List.mem_erase_of_ne (fun e : j = i => outside (e ▸ hj))).mpr (sub hj))
  change i ∈ vs at m
  have pos := List.length_pos_of_mem m
  rw [List.length_erase_of_mem m] at short
  omega

private theorem stolen (r : Strategy b t fixed) (s : CenterSet b xs)
    (len : xs.length = 5) (hit : t ∈ xs) (held : fixed ⊆ xs) :
    Answer (On xs) b := by
  have sub : t :: fixed ⊆ xs := List.cons_subset.mpr ⟨hit,held⟩
  obtain ⟨y,mem,out⟩ : ∃ y ∈ xs, y ∉ t :: fixed := by
    apply Classical.byContradiction
    intro no
    have small := cover_length (xs := t :: fixed) s.distinct
      (fun i m => Classical.byContradiction (fun e => no ⟨i,m,e⟩))
    rw [List.length_cons,r.size,len] at small
    contradiction
  have leg : Free (On (t :: fixed)) b y := ⟨out,s.apart _ mem⟩
  have a := (r.start.step (fun w => noGoal (win_mono r.sub w)) leg).2
  rw [put_on,sameMarks (List.nodup_cons.mpr ⟨out,r.nd⟩)
    (by simp [r.size,len] : (y :: t :: fixed).length = xs.length)
    (List.cons_subset.mpr ⟨mem,sub⟩)] at a
  exact a

theorem after_gap (main : Main) (r : Strategy b t fixed) (xs : List Cell)
    (s : CenterSet b xs) (n : xs.length = 5) (held : fixed ⊆ xs)
    (h : Cell) (g : Gap (On xs) b h) : Safe (On xs) (Put b h) := by
  by_cases hit : t ∈ xs
  · exact forced g (fun q _ => noNew r.sub q)
      (stolen r s n hit held)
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
    exact r.late xs s n held h g free
  have outside : t ∉ p :: xs := fun m => (List.mem_cons.mp m).elim (Ne.symm took) hit
  have here := putSet (extend s ⟨free.1,fun e => free.2 (.inr e)⟩ clear) outside
  have gap := addGap (p := p) g (fun e => free.2 (.inl e)) same
  refine .inr ⟨t,⟨outside,fun e => e.elim same r.free⟩,?_⟩
  rw [putSwitch,r.goal_eq]
  rw [r.goal_eq] at here gap
  exact main_block main here (by simp [n]) gap

theorem fourth (main : Main) (r : Strategy b t fixed) (xs : List Cell)
    (s : CenterSet b xs) (n : xs.length = 4) (held : fixed ⊆ xs)
    (quiet : Quiet (On xs) b) : Safe (On xs) b := by
  by_cases hit : t ∈ xs
  · rw [← sameMarks r.nd (by simp [r.size,n] : (t :: fixed).length = xs.length)
      (List.cons_subset.mpr ⟨hit,held⟩)]
    exact r.start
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
  · exact stolen r now len took inc
  have here := putSet now took
  have calm : Quiet (On (p :: xs)) (Put b t) :=
    fun q hq win => danger ⟨q,⟨hq.1,fun m => hq.2 (.inr m)⟩,win⟩
  refine .inr ⟨t,⟨took,r.free⟩,?_⟩
  rw [r.goal_eq] at here calm ⊢
  exact main _ here len calm


theorem Strategy.toContinue (r : Strategy b t fixed) (main : Main) : Continue b fixed :=
  ⟨fourth main r,after_gap main r⟩

theorem image {b d : Marks} {fixed mapped : List Cell} {f : Cell → Cell}
    (cont : Continue b mapped) (iso : LineAutomorphism f f) (same : b ∘ f = d)
    (fix : mapped = fixed.map f) (center : f 62 = 62) : Continue d fixed := by
  subst d
  have forth {xs : List Cell} (s : CenterSet (b ∘ f) xs) (sub : fixed ⊆ xs) :
      CenterSet b (xs.map f) ∧ mapped ⊆ xs.map f := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · apply List.pairwise_map.mpr
      exact s.distinct.imp (fun {i j} ne eq => ne (by simpa only [iso.left] using congrArg f eq))
    · exact List.mem_map.mpr ⟨62,s.center,center⟩
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      exact s.apart _ hi
    · rw [← Book.on_map iso,iso.win]
      exact s.clear
    · rw [fix]
      exact List.map_subset _ sub
  have back (xs : List Cell) : On (xs.map f) ∘ f = On xs := by
    rw [← Book.on_map iso]
    funext i
    simp only [Function.comp_apply,iso.left]
  constructor
  · intro xs s n sub calm
    obtain ⟨sys,inc⟩ := forth s sub
    have quiet : Quiet (On (xs.map f)) b := by
      rw [← Book.on_map iso]
      intro p hp
      rw [iso.put,iso.win]
      apply calm (f p)
      exact ⟨hp.1,by simpa only [Function.comp_apply,iso.left] using hp.2⟩
    have safe := (cont.short _ sys (by simpa using n) inc quiet).relabel iso
    rwa [back] at safe
  · intro xs s n sub h gap
    obtain ⟨sys,inc⟩ := forth s sub
    have danger : Gap (On (xs.map f)) b (f h) := by
      rw [← Book.on_map iso]
      refine ⟨⟨?_,gap.1.2⟩,?_⟩
      · simpa only [Function.comp_apply,iso.left] using gap.1.1
      rw [iso.put,iso.left,iso.win]
      exact gap.2
    have safe := (cont.later _ sys (by simpa using n) inc (f h) danger).relabel iso
    rwa [back,← iso.put] at safe


end Cube5.CenterTriangle.Sharp

import Cube5.SwitchColor
import Cube5.Turn
import Cube5.ReducedHeat
namespace Cube5.Turn
open Orbit Exchange
abbrev wall := Put MainFour 64

def targets (xs : List Cell) : Prop :=
  Board [62] wall 4 xs ∧
    (ReducedHeat.Keep (On xs) ∨
      if 72 ∈ xs then SwitchColor.three (extras [62,72] xs)
      else SwitchColor.pick (extras [62] xs))

abbrev Main := Reduced targets wall

private theorem urgent (plan : Main) {xs : List Cell} (base : Board [62] wall 4 xs)
    (clear : ¬ Win (On xs)) (p : Cell) (hp : Free (On xs) wall p)
    (no : ¬ Win wall) (danger : ¬ Quiet (Put (On xs) p) wall) :
    Delay.Answer (Put (On xs) p) wall := by
  have gap : ∃ h, Delay.Gap (Put (On xs) p) wall h := by
    apply Classical.byContradiction
    intro none
    exact danger (fun i legal win => none ⟨i,legal,win⟩)
  obtain ⟨h,threat⟩ := gap
  rw [put_on] at threat ⊢
  have start : CenterSet wall xs :=
    ⟨base.distinct,base.required (by simp),base.apart,clear⟩
  obtain ⟨y,_,_,before,size,quiet,keep,legal,same⟩ :=
    ReducedHeat.predecessor start base.size base.quiet hp threat
  have entry : targets ((p :: xs).erase y) := by
    refine ⟨⟨size,before.distinct,?_,before.apart,quiet⟩,.inl keep⟩
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact before.center
  have reply := ((expand plan _ entry).step no legal).2
  rwa [same] at reply

private theorem split (plan : Main) {xs : List Cell} (base : Board [62] wall 4 xs)
    (taken : 72 ∈ xs) (clear : ¬ Win (On xs)) : Safe (On xs) wall := by
  have book : ∀ ys, Board [62,72] wall 3 ys →
      SwitchColor.three (extras [62,72] ys) → Safe (On ys) wall := by
    intro ys s ok
    have h : 72 ∈ ys := s.required (by decide)
    refine expand plan ys ⟨⟨s.size,s.distinct,?_,s.apart,s.quiet⟩,?_⟩
    · exact List.Subset.trans (by decide : ([62] : List Cell) ⊆ [62,72]) s.required
    · exact .inr (by rw [if_pos h];exact ok)
  have step : Board [62,72] wall 3 xs := by
    refine ⟨base.size,base.distinct,?_,base.apart,base.quiet⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | rest
    · exact base.required (by simp)
    · obtain rfl := List.mem_singleton.mp rest; exact taken
  apply replay (pick := SwitchColor.three) book step clear (urgent plan base clear)
  intro p _
  have length := extra_length (by decide : ([62,72] : List Cell).Nodup) step.distinct step.required
  rw [step.size] at length
  exact SwitchColor.three_ok (p :: extras [62,72] xs) (by rw [List.length_cons]; change (extras [62,72] xs).length + 2 = 3 + 2 at length; omega)

private theorem oriented (plan : Main) {xs : List Cell} (s : CenterSet MainFour xs)
    (size : xs.length = 5) (calm : Quiet (On xs) MainFour) (open64 : 64 ∉ xs)
    (orient : 72 ∈ xs ∨ SwitchColor.Ready (extras [62] xs)) : Safe (On xs) wall := by
  have extend {ys : List Cell} (r : Board [62] wall 4 ys) : ¬ Win (On ys) := by
    have room : ∃ p, Free (On ys) wall p := by
      apply Classical.byContradiction
      intro no
      have all : ∀ i ∈ List.finRange 125, i ∈ ys ++ [64,83,100,91,0] := by
        intro i _
        by_cases used : i ∈ ys
        · exact List.mem_append_left _ used
        have h : wall i := Classical.byContradiction (fun bad => no ⟨i,used,bad⟩)
        exact List.mem_append_right ys (List.mem_cons.mpr h)
      have bound := cover_length (l := List.finRange 125) (by decide +kernel) all
      simp [r.size] at bound
    obtain ⟨p,hp⟩ := room
    exact fun w => r.quiet p hp (win_mono (fun _ h => .inr h) w)
  have start : Board [62] wall 4 xs := by
    refine ⟨size,s.distinct,?_,?_,fun p hp => calm p ⟨hp.1,fun h => hp.2 (.inr h)⟩⟩
    · intro i hi
      obtain rfl := List.mem_singleton.mp hi
      exact s.center
    · intro i hi h
      exact h.elim (fun e => open64 (e ▸ hi)) (s.apart _ hi)
  rcases orient with taken | ready
  · exact split plan start taken s.clear
  have all : ∀ ys, Board [62] wall 4 ys →
      SwitchColor.pick (extras [62] ys) → Safe (On ys) wall := by
    intro ys base pick
    by_cases taken : 72 ∈ ys
    · exact split plan base taken (extend base)
    exact expand plan _ ⟨base,.inr (by rw [if_neg taken];exact pick)⟩
  exact replay (pick := SwitchColor.pick) all start s.clear (urgent plan start s.clear) (fun p _ => ready p)

private abbrev swap := CubeMove.swapXY.act

private theorem mapExtras (xs : List Cell) :
    extras [62] (xs.map swap) = (extras [62] xs).map swap := by
  have same (i : Cell) : swap i = 62 ↔ i = 62 := by
    constructor
    · intro h
      have eq := congrArg swap h
      rw [show swap (swap i) = i from CubeMove.swapXY.symmetry.left i,
        show swap 62 = 62 from CubeMove.swapXY.center] at eq
      exact eq
    · rintro rfl;exact CubeMove.swapXY.center
  unfold extras
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.mem_singleton,decide_not] at ih
    by_cases eq : i = 62 <;> simp [List.filter, same, eq, ih, show swap 62 = 62 from CubeMove.swapXY.center]

theorem choose (plan : Main) : Choice := by
  intro xs s size calm both
  have length := extra_length (fixed := [62]) (by decide) s.distinct
    (by intro i hi; obtain rfl := List.mem_singleton.mp hi;exact s.center)
  rw [size] at length
  by_cases possible : 64 ∉ xs ∧ (72 ∈ xs ∨ SwitchColor.Ready (extras [62] xs))
  · exact ⟨64,.inl rfl,⟨possible.1,by unfold MainFour On;decide⟩,oriented plan s size calm possible.1 possible.2⟩
  have missing : 72 ∉ xs := fun taken => possible ⟨fun old => both ⟨old,taken⟩,.inl taken⟩
  have sym : LineAutomorphism swap swap := CubeMove.swapXY.symmetry
  have same : MainFour ∘ swap = MainFour := (Twin.stable (f := swap) (by simp [swap,Twin.moves])).2.1
  have mapped : On (xs.map swap) = On xs ∘ swap := by
    funext i
    apply propext
    simp only [On,Function.comp_apply,List.mem_map]
    exact ⟨by rintro ⟨j,hj,rfl⟩;rwa [sym.left],fun h => ⟨swap i,h,sym.left i⟩⟩
  have inward : CenterSet MainFour (xs.map swap) := by
    constructor
    · apply List.pairwise_map.mpr
      exact s.distinct.imp (fun {i j} ne eq => ne (by simpa only [sym.left] using congrArg swap eq))
    · exact List.mem_map.mpr ⟨62,s.center,CubeMove.swapXY.center⟩
    · intro i hi
      change On (xs.map swap) i at hi
      rw [mapped] at hi
      rw [← same]
      exact s.apart _ hi
    · rw [mapped,sym.win]
      exact s.clear
  have quiet : Quiet (On (xs.map swap)) MainFour := by
    rw [mapped,← same]
    intro p hp
    rw [sym.put,sym.win]
    exact calm _ hp
  have fresh : 64 ∉ xs.map swap := by
    change ¬ On (xs.map swap) 64
    rw [mapped,Function.comp_apply,show swap 64 = 72 by decide +kernel]
    exact missing
  have accept : 72 ∈ xs.map swap ∨ SwitchColor.Ready (extras [62] (xs.map swap)) := by
    by_cases used : 64 ∈ xs
    · exact .inl (List.mem_map.mpr ⟨64,used,by decide +kernel⟩)
    rw [mapExtras]
    exact .inr ((SwitchColor.either _ (by simpa using length)).resolve_left
      (fun choice => possible ⟨used,.inr choice⟩))
  have after := (oriented plan inward (by simpa using size) quiet fresh accept).relabel sym
  have again : On (xs.map swap) ∘ swap = On xs := by
    rw [mapped]
    funext i
    simp only [Function.comp_apply,sym.left]
  have back : wall ∘ swap = Put MainFour 72 := by
    have pull := sym.put MainFour 72
    rw [same,show swap 72 = 64 by decide +kernel] at pull
    exact pull.symm
  rw [again,back] at after
  exact ⟨72,.inr rfl,⟨missing,by unfold MainFour On;decide⟩,after⟩

end Cube5.Turn

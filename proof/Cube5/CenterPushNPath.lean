import Cube5.CenterPushNSeats

namespace Cube5.CenterPushN
open CenterTriangle CenterTriangle.Sharp Book

abbrev Inner := CubeMove.inner.act
abbrev Valid (x y : Cell) : Prop :=
  [x,y,62].Nodup ∧ x ∉ [0,24,104,33,91] ∧ y ∉ [0,24,104,33,91] ∧
    allowed x y = true ∧ allowed (Inner x) (Inner y) = true

abbrev Supply := ∀ x y, allowed x y = true → Pair x y

private theorem normal (main : Main) (jobs : Supply) (x y : Cell)
    (ok : Valid x y) : Safe (On [x,y,62]) (On [104,24,0]) := by
  obtain ⟨nd,hx,hy,a,b⟩ := ok
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hx hy
  have left : Continue (Put (On [104,24,0]) 33) [x,y,62] := by
    rw [put_on]
    exact next main (jobs _ _ a)
      (List.nodup_cons.mpr ⟨by simp [Ne.symm hx.2.2.2.2,Ne.symm hy.2.2.2.2],nd⟩)
  have right : Continue (Put (On [104,24,0]) 91) [x,y,62] := by
    have iso := CubeMove.inner.symmetry
    have dn : [91,Inner x,Inner y,62].Nodup := by
      rw [show ([91,Inner x,Inner y,62] : List Cell) = [33,x,y,62].map Inner by rfl]
      apply List.pairwise_map.mpr
      have old : [33,x,y,62].Nodup := List.nodup_cons.mpr
        ⟨by simp [Ne.symm hx.2.2.2.1,Ne.symm hy.2.2.2.1],nd⟩
      exact old.imp (fun {i j} ne eq => ne (by simpa only [Inner,iso.left] using congrArg Inner eq))
    refine Sharp.image (next main (jobs _ _ b) dn) iso ?_ rfl (by decide +kernel)
    have eq : ∀ i : Cell, base (Inner i) ↔ Put (On [104,24,0]) 91 i := by
      unfold base pieces Put On
      decide +kernel
    exact funext fun i => propext (eq i)
  refine three left right (by decide) (by unfold On; decide) (by unfold On; decide)
    (fun l hl inc => ?_) ⟨nd,by simp,?_,on_short (by simp)⟩ rfl (fun _ h => h) ?_ ?_
  · have geom : Geometry (On [104,24,0]) [62] 33 91 := by
      unfold Geometry On
      decide +kernel
    exact geom l hl (fun i hi => inc i (List.mem_cons_of_mem x (List.mem_cons_of_mem y hi)))
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    · simp [On,hx]
    · simp [On,hy]
    · unfold On; decide
  · simp [Ne.symm hx.2.2.2.1,Ne.symm hy.2.2.2.1]
  · simp [Ne.symm hx.2.2.2.2,Ne.symm hy.2.2.2.2]

abbrev Pick := Cell × Cell × Cell × List CubeMove

abbrev Good (x s y : Cell) (k : Pick) : Prop :=
  k.1 ∉ [x,y,62,s,0] ∧ Valid k.2.1 k.2.2.1 ∧
  (∀ p ∈ [k.2.1,k.2.2.1,62], act k.2.2.2 p ∈ [y,x,62]) ∧
  (∀ p ∈ ([104,24,0] : List Cell), act k.2.2.2 p ∈ [k.1,s,0])

def Second (x : Cell) := ∃ s : Cell, s ∉ [x,62] ∧ s ∉ [0] ∧ Safe (On [x,62]) (On [s,0])

abbrev Checked (x s : Cell) (rows : List Pick) :=
  s ∉ [x,62,0] ∧ ∀ y : Cell, y ∈ [x,62,s,0] ∨ Good x s y (rows[y.val]?.getD (0,0,0,[]))

theorem second (main : Main) (jobs : Supply) {x s : Cell} {rows : List Pick}
    (ok : Checked x s rows) : Second x := by
  have leg := ok.1
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at leg
  refine ⟨s,by simp [leg],by simp [leg],short_step (by simp) ?_⟩
  intro y hy oy
  have use := (ok.2 y).resolve_left (by simp_all only [List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true])
  generalize rows[y.val]?.getD (0,0,0,[]) = k at use
  obtain ⟨t,i,j,ms⟩ := k
  change Good x s y (t,i,j,ms) at use
  obtain ⟨fresh,valid,xhit,ohit⟩ := use
  change t ∉ [x,y,62,s,0] at fresh
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at fresh
  refine ⟨t,by simp [fresh],by simp [fresh],?_⟩
  obtain ⟨g,u⟩ := reversible ms
  have saved := (normal main jobs i j valid).relabel u.symm
  rw [on_map u,on_map u] at saved
  have nd : ([i,j,62].map (act ms)).Nodup := by
    apply List.pairwise_map.mpr
    exact valid.1.imp (fun {p q} ne eq => ne (by simpa only [u.left] using congrArg g eq))
  have eq : On ([i,j,62].map (act ms)) = On [y,x,62] := by
    refine sameMarks nd (by simp) ?_
    intro p m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    exact xhit q hq
  rw [eq] at saved
  apply saved.more_defense
  intro p m
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (show p ∈ [104,24,0].map (act ms) from m)
  exact ohit q hq

theorem Second.send {x y : Cell} (plan : Second x) (ms : List CubeMove)
    (ok : act ms 0 = 0 ∧ act ms 62 = 62 ∧ act ms x = y) : Second y := by
  obtain ⟨s,fx,fo,play⟩ := plan
  obtain ⟨g,u⟩ := reversible ms
  have saved := play.relabel u.symm
  rw [on_map u,on_map u] at saved
  simp only [List.map_cons,List.map_nil,ok.1,ok.2.1,ok.2.2] at saved
  have inj {i j} (e : act ms i = act ms j) : i = j := by
    simpa only [u.left] using congrArg g e
  refine ⟨act ms s,?_,?_,saved⟩
  · rw [← ok.2.2,← ok.2.1]
    exact fun m => fx ((List.mem_cons.mp m).elim (fun e => by simp [inj e])
      (fun e => by simp [inj (List.mem_singleton.mp e)]))
  · intro h
    exact fo (List.mem_singleton.mpr (inj ((List.mem_singleton.mp h).trans ok.1.symm)))

end Cube5.CenterPushN

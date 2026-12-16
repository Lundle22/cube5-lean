import Cube5.NormalDirectLines

namespace Cube5.NormalDirect
open CenterTriangle CenterTriangle.Sharp CenterPushN Book

private theorem normal (main : Main) (jobs : Jobs) (x y : Cell)
    (ok : Valid x y) : Safe (On [x,y,62]) (On [104,24,0]) := by
  obtain ⟨nd,hx,hy,a,b⟩ := ok
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hx hy
  have left : Continue (Put (On [104,24,0]) 33) [x,y,62] := by
    rw [put_on]
    exact proceed main (seat jobs a) (service jobs a)
      (List.nodup_cons.mpr ⟨by simp [Ne.symm hx.2.2.2.2,Ne.symm hy.2.2.2.2],nd⟩)
  have right : Continue (Put (On [104,24,0]) 91) [x,y,62] := by
    have iso := CubeMove.inner.symmetry
    have dn : [91,Inner x,Inner y,62].Nodup := by
      rw [show ([91,Inner x,Inner y,62] : List Cell) = [33,x,y,62].map Inner by rfl]
      apply List.pairwise_map.mpr
      have old : [33,x,y,62].Nodup := List.nodup_cons.mpr
        ⟨by simp [Ne.symm hx.2.2.2.1,Ne.symm hy.2.2.2.1],nd⟩
      exact old.imp (fun {i j} ne eq => ne (by simpa only [Inner,iso.left] using congrArg Inner eq))
    refine Sharp.image (proceed main (seat jobs b) (service jobs b) dn) iso ?_ rfl (by decide +kernel)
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

private theorem carry (main : Main) (jobs : Jobs) {x s : Cell} {rows : List Pick}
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

private def initial : List Cell := [1,2,4,6,7,8,9,12,14,31,32,33,34,37,38,39,44,49,64,74,124]

private theorem branch1 (main : Main) (jobs : Jobs) : Second 1 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows0 Cube5.CenterPushN.ok1)

private theorem branch2 (main : Main) (jobs : Jobs) : Second 2 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows0 Cube5.CenterPushN.ok2)

private theorem branch4 (main : Main) (jobs : Jobs) : Second 4 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows0 Cube5.CenterPushN.ok4)

private theorem branch6 (main : Main) (jobs : Jobs) : Second 6 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows1 Cube5.CenterPushN.ok6)

private theorem branch7 (main : Main) (jobs : Jobs) : Second 7 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows1 Cube5.CenterPushN.ok7)

private theorem branch8 (main : Main) (jobs : Jobs) : Second 8 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows1 Cube5.CenterPushN.ok8)

private theorem branch9 (main : Main) (jobs : Jobs) : Second 9 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows2 Cube5.CenterPushN.ok9)

private theorem branch12 (main : Main) (jobs : Jobs) : Second 12 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows2 Cube5.CenterPushN.ok12)

private theorem branch14 (main : Main) (jobs : Jobs) : Second 14 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows2 Cube5.CenterPushN.ok14)

private theorem branch31 (main : Main) (jobs : Jobs) : Second 31 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows3 Cube5.CenterPushN.ok31)

private theorem branch32 (main : Main) (jobs : Jobs) : Second 32 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows3 Cube5.CenterPushN.ok32)

private theorem branch33 (main : Main) (jobs : Jobs) : Second 33 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows3 Cube5.CenterPushN.ok33)

private theorem branch34 (main : Main) (jobs : Jobs) : Second 34 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows4 Cube5.CenterPushN.ok34)

private theorem branch37 (main : Main) (jobs : Jobs) : Second 37 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows4 Cube5.CenterPushN.ok37)

private theorem branch38 (main : Main) (jobs : Jobs) : Second 38 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows4 Cube5.CenterPushN.ok38)

private theorem branch39 (main : Main) (jobs : Jobs) : Second 39 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows5 Cube5.CenterPushN.ok39)

private theorem branch44 (main : Main) (jobs : Jobs) : Second 44 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows5 Cube5.CenterPushN.ok44)

private theorem branch49 (main : Main) (jobs : Jobs) : Second 49 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows5 Cube5.CenterPushN.ok49)

private theorem branch64 (main : Main) (jobs : Jobs) : Second 64 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows6 Cube5.CenterPushN.ok64)

private theorem branch74 (main : Main) (jobs : Jobs) : Second 74 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows6 Cube5.CenterPushN.ok74)

private theorem branch124 (main : Main) (jobs : Jobs) : Second 124 :=
  carry main jobs (reuseSeat% Cube5.CenterPushNRows6 Cube5.CenterPushN.ok124)

private theorem orbit (main : Main) (jobs : Jobs) {x : Cell} (ok : x ∈ initial) : Second x := by
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch1 main jobs
  · exact branch2 main jobs
  · exact branch4 main jobs
  · exact branch6 main jobs
  · exact branch7 main jobs
  · exact branch8 main jobs
  · exact branch9 main jobs
  · exact branch12 main jobs
  · exact branch14 main jobs
  · exact branch31 main jobs
  · exact branch32 main jobs
  · exact branch33 main jobs
  · exact branch34 main jobs
  · exact branch37 main jobs
  · exact branch38 main jobs
  · exact branch39 main jobs
  · exact branch44 main jobs
  · exact branch49 main jobs
  · exact branch64 main jobs
  · exact branch74 main jobs
  · exact branch124 main jobs


theorem ordinary (main : Main) (jobs : Jobs) {x : Cell} (free : x ∉ [0,62,24,104,120]) :
    Second x := by
  let m := (reuseSeat% Cube5.CenterPushNormal Cube5.CenterPushN.moves)[x.val]?.getD (1,[])
  have route : m.1 ∈ initial ∧ act m.2 0 = 0 ∧ act m.2 62 = 62 ∧ act m.2 m.1 = x :=
    (reuseSeat% Cube5.CenterPushNormal Cube5.CenterPushN.complete) x free
  exact (orbit main jobs route.1).send m.2 route.2

/-- Same opening as CenterPushN, with direct X6 answers for the off-center lines. -/
theorem center (main : Main) (jobs : Jobs) (anchor : Sharp.Anchor) (late : Sharp.Late) :
    CenterDefense := by
  unfold CenterDefense
  rw [one_on,one_on]
  apply short_step (by simp)
  intro x hx ox
  by_cases special : x ∈ [24,104,120]
  · exact Sharp.special main anchor late special
  exact ordinary main jobs (by simpa only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    using (show x ≠ 0 ∧ x ≠ 62 ∧ x ∉ [24,104,120] from
      ⟨fun h => ox (by simp [h]),fun h => hx (by simp [h]),special⟩))

end Cube5.NormalDirect
#print axioms Cube5.NormalDirect.center

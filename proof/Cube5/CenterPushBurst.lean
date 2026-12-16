import Cube5.CenterPushRemaining

namespace Cube5.Burst
open Delay CenterPush Triangle

abbrev origin : List Cell := [64,52,12,0,24,33,91,104]
abbrev base : Marks := On origin

/-- z is the move after the third forced X reply. -/
structure Stencil where
  third : Cell
  lastX : Cell
  z : Cell
  table : Table
  slots : List Cell
  roots : List Cell

namespace Stencil

def startX (s : Stencil) : List Cell := [s.lastX,84,18,62]
def startO (s : Stencil) : List Cell := s.z :: s.third :: 44 :: 6 :: origin

def Local (s : Stencil) : Prop :=
  ((s.third = 78 ∧ s.lastX = 26) ∨ (s.third = 26 ∧ s.lastX = 78)) ∧
  s.z ∉ s.third :: 44 :: 6 :: origin ∧
  (∀ i ∈ s.slots ++ s.roots, i ∉ s.startX ∧ i ∉ s.startO ∧
      s.table.mate i = i ∧ (s.table.left i ≠ i → i ∈ s.slots)) ∧
  (∀ i ∈ s.slots, s.table.left i = s.table.right i)

instance (s : Stencil) : Decidable s.Local := by unfold Local; infer_instance

def valid (s : Stencil) : Bool :=
  checked s.table s.startX s.startO && decide s.Local

def Match (s : Stencil) (ds : List Cell) : Prop :=
  Fits s.table s.slots s.roots ds

variable {s : Stencil} {ds : List Cell}

theorem finish (ok : s.valid = true) (fit : s.Match ds) :
    Threat.Held (On (s.lastX :: 84 :: 18 :: 62 :: ds)) (On (s.third :: 44 :: 6 :: origin)) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨test,_,out,members,privateSlot⟩ := ok
  let pool := s.slots ++ s.roots
  have room : Flexible s.table (On s.startX) (On s.startO) s.slots pool
      (Along s.table pool) := by
    refine ⟨?_,fun i h => ⟨List.mem_append_left _ h,privateSlot _ h⟩,
      fun l hl _ hi _ hit _ edge => edge.2 _ hl hi hit,fun _ _ _ edge => edge.1⟩
    intro i hi
    obtain ⟨a,b,c,d⟩ := members i hi
    exact ⟨⟨a,b⟩,c,d⟩
  obtain ⟨inc,f,move,inj⟩ := fit
  have saved := flexible_standing test room (On ds) (fun _ hi => inc hi)
    ⟨f,fun i hi => ⟨(move i hi).1.1,move i hi⟩,inj⟩
  have eq : (fun i => On s.startX i ∨ On ds i) = On (s.lastX :: 84 :: 18 :: 62 :: ds) := by
    funext i
    exact propext (by simp [On,startX,or_assoc])
  rw [startO,← put_on,eq] at saved
  have notZ : ¬ On (s.lastX :: 84 :: 18 :: 62 :: ds) s.z := by
    have fixed : s.z ∉ s.startX := by
      have apart := (of_decide_eq_true (show decide (Valid s.table s.startX s.startO) = true
        from test)).1
      exact fun m => apart _ m (List.mem_cons_self ..)
    have more : s.z ∉ ds := fun m => (members _ (inc m)).2.1 (List.mem_cons_self ..)
    rw [← eq]
    exact fun h => h.elim fixed more
  exact ⟨saved.step.1,.inr ⟨s.z,⟨notZ,out⟩,saved⟩⟩

end Stencil

def Press (x o : Marks) (u v : Cell) : Prop :=
  Free x o u ∧ Free x (Put o u) v ∧ Quiet x (Put o u)

theorem press {x o : Marks} {u v : Cell} (ready : Press x o u v)
    (win : Win (Put (Put o u) v)) (next : Answer (Put x v) (Put o u)) :
    Answer x o := by
  obtain ⟨fu,fv,calm⟩ := ready
  have clear : ¬ Win x := fun w => calm v fv (win_mono (fun _ t => .inr t) w)
  refine .inr ⟨u,fu,Safe.of_step clear (.inr ?_)⟩
  intro p fp
  by_cases eq : p = v
  · subst p
    exact ⟨calm v fp,next⟩
  obtain ⟨now,free,_,safe⟩ := Counter.deviation calm fv win fp eq
  exact ⟨now,.inr ⟨v,free,safe⟩⟩

def Applies (s : Stencil) (x : Marks) : Prop :=
  Press x base 6 18 ∧
  Press (Put x 18) (Put base 6) 44 84 ∧
  Press (Put (Put x 18) 84) (Put (Put base 6) 44) s.third s.lastX ∧
  ∃ ds, x = On (62 :: ds) ∧ s.Match ds

set_option maxHeartbeats 2000000 in
theorem applies {s : Stencil} {x : Marks} (ok : s.valid = true) (hit : Applies s x) :
    Answer x base := by
  obtain ⟨first,second,third,ds,rfl,fit⟩ := hit
  have dir : (s.third = 78 ∧ s.lastX = 26) ∨ (s.third = 26 ∧ s.lastX = 78) := by
    simp only [Stencil.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.2.1
  have w1 : Win (Put (Put base 6) 18) := by
    exact ⟨[0,6,12,18,24],by decide +kernel,by unfold base origin On Put; decide⟩
  have w2 : Win (Put (Put (Put base 6) 44) 84) := by
    exact ⟨[24,44,64,84,104],by decide +kernel,by unfold base origin On Put; decide⟩
  have w3 : Win (Put (Put (Put (Put base 6) 44) s.third) s.lastX) := by
    refine ⟨[0,26,52,78,104],by decide +kernel,?_⟩
    rcases dir with ⟨t,l⟩ | ⟨t,l⟩ <;> rw [t,l] <;> unfold base origin On Put <;> decide
  apply press first w1
  apply press second w2
  apply press third w3
  unfold base
  simp only [put_on]
  exact (Stencil.finish ok fit).answer

def Covers (book : List Stencil) (x : Marks) : Prop :=
  ∃ s ∈ book, ∃ f g, LineAutomorphism f g ∧ base ∘ f = base ∧ Applies s (x ∘ f)

theorem covered {book : List Stencil} {x : Marks} (cert : ∀ s ∈ book, s.valid = true)
    (hit : Covers book x) : Answer x base := by
  obtain ⟨s,m,f,g,u,eq,case⟩ := hit
  have ans := applies (cert s m) case
  rw [← eq] at ans
  rcases ans with full | ⟨q,fq,next⟩
  · exact .inl (fun p fp => full (g p) (by simpa only [Free,Function.comp_apply,u.right] using fp))
  refine .inr ⟨f q,fq,?_⟩
  rw [u.put] at next
  have rev := next.relabel u.symm
  have cancel (a : Marks) : (a ∘ f) ∘ g = a := by
    funext i
    simp only [Function.comp_apply,u.right]
  rwa [cancel,cancel] at rev

end Cube5.Burst

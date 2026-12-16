import Cube5.CenterPushCampaign
import Cube5.CenterPushNCore

namespace Cube5.Resume
open CenterTriangle CenterPush Delay

abbrev groups : List (List Cell) := [[6,12,18],[26,52,78],[44,64,84]]

/-- Reaching one pending endpoint early is allowed. -/
def Spread (x : Marks) : Prop :=
  ∀ g ∈ groups, ∀ i ∈ g, ∀ j ∈ g, x i → x j → i = j

/-- On each diagonal, start with one O. Once X enters, O may also
    take the other free point, closing that diagonal. -/
def Candidate (x o : Marks) (p : Cell) : Prop :=
  Free x o p ∧ ∃ g ∈ groups, p ∈ g ∧ ((∀ i ∈ g, ¬ o i) ∨ ∃ i ∈ g, x i)

/-- A forced off-diagonal block may interrupt the schedule. The
    next O turn resumes with that block permanently in place. -/
def Move (x o : Marks) (q : Cell) : Prop :=
  Candidate x o q ∨ Gap x o q

theorem Move.free {x o : Marks} {q : Cell} (h : Move x o q) : Free x o q :=
  h.elim And.left And.left

abbrev Pred := Marks → Marks → Prop

/-- A fully checked attack may skip any steps that happened earlier. -/
inductive Attack (leaf : Pred) : Pred
  | endgame {x o} : leaf x o → Attack leaf x o
  | projection {x o ts} : Threat.Ready x o ts → Threat.All Threat.Held x o ts → Attack leaf x o
  | force {x o u v} : Burst.Press x o u v → Win (Put (Put o u) v) →
      Attack leaf (Put x v) (Put o u) → Attack leaf x o

variable {x o b : Marks} {xs : List Cell} {leaf : Pred} {r : Rule} {k : Nat}

theorem Attack.sound (verify : ∀ {x o}, leaf x o → Answer x o)
    (use : Attack leaf x o) : Answer x o := by
  induction use with
  | endgame h => exact verify h
  | projection ready defend => exact Threat.answer ready defend
  | force press win _ ih => exact Burst.press press win ih

def Finish (x o : Marks) : Prop :=
  ∃ s ∈ Burst.catalogue, ∃ ds, s.Match ds ∧
    x = On (s.lastX :: 84 :: 18 :: 62 :: ds) ∧
    ∀ i, On (s.third :: 44 :: 6 :: Burst.origin) i → o i

def Reoriented (d : Pred) (x o : Marks) : Prop :=
  ∃ f g, LineAutomorphism f g ∧ d (x ∘ f) (o ∘ f)

theorem reorient (verify : ∀ {x o}, leaf x o → Answer x o)
    (use : Reoriented leaf x o) : Answer x o := by
  obtain ⟨f,g,u,hit⟩ := use
  rcases verify hit with full | ⟨q,fq,next⟩
  · exact .inl (fun p fp => full (g p) (by simpa only [Free,Function.comp_apply,u.right] using fp))
  refine .inr ⟨f q,fq,?_⟩
  rw [u.put] at next
  have rev := next.relabel u.symm
  have cancel (a : Marks) : (a ∘ f) ∘ g = a := by
    funext i
    simp only [Function.comp_apply,u.right]
  rwa [cancel,cancel] at rev

theorem extra {v : Marks} (h : Answer x v) (more : ∀ i, v i → o i) : Answer x o := by
  by_cases room : ∃ i, Free x o i
  · obtain ⟨i,fi⟩ := room
    obtain full | ⟨q,fq,safe⟩ := h
    · exact (full i ⟨fi.1,fun t => fi.2 (more i t)⟩).elim
    by_cases used : o q
    · exact .inr ⟨i,fi,safe.more_defense (fun j t =>
        .inr (t.elim (fun e => e.symm ▸ used) (more j)))⟩
    exact .inr ⟨q,⟨fq.1,used⟩,safe.more_defense (fun j t => t.imp_right (more j))⟩
  exact .inl (fun i f => room ⟨i,f⟩)

theorem finish (hit : Finish x o) : Answer x o := by
  obtain ⟨s,m,ds,fit,rfl,more⟩ := hit
  exact extra (Burst.Stencil.finish (Burst.catalogue_ok _ m) fit).answer more

/-- A history begins at the first O turn. It retains the tactical
    test at every preceding placement along this schedule. -/
inductive Route (r : Rule) (root : List Cell → Prop) (b : Marks) :
    List Cell → Marks → Prop
  | start {xs} : root xs → CenterSet b xs → Single (On xs) b → Route r root b xs b
  | next {xs o q p} : Route r root b xs o → Move (On xs) o q →
      r.use xs.length (On xs) (Put o q) → Free (On xs) (Put o q) p →
      Route r root b (p :: xs) (Put o q)

variable {root : List Cell → Prop}

theorem Route.valid (route : Route r root b xs o) : CenterSet o xs ∧ Single (On xs) o := by
  induction route with
  | start _ s one => exact ⟨s,one⟩
  | @next xs o q p _ move guard free ih =>
    have clear := (r.stable guard).1 p free
    have one := (r.stable guard).2 p free
    rw [put_on] at clear one
    exact ⟨extend (putSet ih.1 move.free.1) free clear,one⟩

def Next (r : Rule) (xs : List Cell) (o : Marks) : Prop :=
  ∃ q, Move (On xs) o q ∧ r.use xs.length (On xs) (Put o q)

/-- Only failed guards and completed
    schedules outside the attack library require an extra defense. -/
def Remaining (leaf : Pred) (r : Rule) (root : List Cell → Prop) (b : Marks) : Prop :=
  ∀ xs o, Route r root b xs o → ¬ Next r xs o → ¬ Attack leaf (On xs) o → Answer (On xs) o

private theorem run (verify : ∀ {x o}, leaf x o → Answer x o)
    (jobs : Remaining leaf r root b) (route : Route r root b xs o)
    (n : Nat) (pool : List Cell) (size : pool.length ≤ n)
    (cover : ∀ i, ¬ o i → i ∈ pool) : Answer (On xs) o := by
  induction n generalizing pool xs o with
  | zero =>
    by_cases hit : Attack leaf (On xs) o
    · exact hit.sound verify
    refine jobs xs o route ?_ hit
    rintro ⟨q,move,_⟩
    have empty : pool = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [empty] using cover q move.free.2
  | succ n ih =>
    by_cases hit : Attack leaf (On xs) o
    · exact hit.sound verify
    by_cases active : Next r xs o
    · obtain ⟨q,move,guard⟩ := active
      have inside : q ∈ pool := cover q move.free.2
      refine .inr ⟨q,move.free,Safe.of_step route.valid.1.clear (.inr ?_)⟩
      intro p fp
      have clear := (r.stable guard).1 p fp
      rw [put_on] at clear ⊢
      refine ⟨clear,ih (.next route move guard fp) (pool.erase q) ?_ ?_⟩
      · rw [List.length_erase_of_mem inside]
        omega
      · intro i out
        exact (List.mem_erase_of_ne (fun e => out (.inl e))).mpr
          (cover i (fun old => out (.inr old)))
    exact jobs xs o route active hit

theorem answer (verify : ∀ {x o}, leaf x o → Answer x o)
    (jobs : Remaining leaf r root b) (start : root xs)
    (s : CenterSet b xs) (one : Single (On xs) b) : Answer (On xs) b :=
  run verify jobs (.start start s one) 125 (List.finRange 125) (by simp)
    (fun i _ => in_board i)

theorem begin_at (verify : ∀ {x o}, leaf x o → Answer x o)
    (jobs : Remaining leaf r root b) (s : CenterSet b xs) (len : xs.length ≤ 5)
    (calm : Quiet (On xs) b) (start : ∀ p, Free (On xs) b p → root (p :: xs)) :
    Safe (On xs) b := by
  apply Safe.of_step s.clear
  right
  intro p fp
  have clear := calm p fp
  rw [put_on] at clear ⊢
  refine ⟨clear,answer verify jobs (start p fp) (extend s fp clear) ?_⟩
  intro i j a c
  exact gap_unique (xs := p :: xs) (fun _ m => m) (by simp; omega)
    a.1.1 c.1.1 a.2 c.2 clear

def mainStart (xs : List Cell) := xs.length = 6

theorem main_of (verify : ∀ {x o}, leaf x o → Answer x o)
    (jobs : Remaining leaf r mainStart goal) : Main := by
  intro xs s len calm
  exact begin_at verify jobs s (by omega) calm (fun _ _ => by simp [mainStart,len])

theorem main (jobs : Remaining (Reoriented Finish) r mainStart goal) : Main :=
  main_of (reorient finish) jobs

end Cube5.Resume

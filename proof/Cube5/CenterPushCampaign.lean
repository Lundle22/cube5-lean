import Cube5.CenterPushCatalogue

namespace Cube5.Burst
open CenterTriangle CenterPush Delay

abbrev region : List Cell := [6,12,18,26,52,78,44,64,84]
abbrev threats : Threat.Pairs := [(6,18),(44,84),(78,26)]

def Clean (xs : List Cell) : Prop := ∀ p ∈ region, p ∉ xs

def Previous (r : Rule) (n : Nat) (xs : List Cell) (o : Marks) : Prop :=
  ∃ p ys, xs = p :: ys ∧ Clean ys ∧ Free (On ys) o p ∧ r.use (n-1) (On ys) o

/-- The first interruption occurs when X touches one of the three
    diagonals or the proposed O placement fails its tactical test. -/
def Interrupt (r : Rule) (n : Nat) (o : Marks) (q : Cell) : Prop :=
  ∀ xs, CenterSet o xs → xs.length = n → Single (On xs) o →
    (n = 6 ∨ Previous r n xs o) →
    ¬ (Clean xs ∧ r.use n (On xs) (Put o q)) → Answer (On xs) o

/-- The second condition considers the virtual defenses before X9.
    If X9 already preempted a pair, it need not be free any longer. -/
def Ninth (r : Rule) : Prop :=
  ∀ xs, CenterSet base xs → xs.length = 9 → Single (On xs) base →
    (∃ p ys, xs = p :: ys ∧ Clean ys ∧ Free (On ys) base p ∧ r.use 8 (On ys) base ∧
      ¬ Threat.All Threat.Standing (On ys) base threats) →
    ¬ Covers catalogue (On xs) →
    ¬ (Clean xs ∧ Threat.All Threat.Held (On xs) base threats) →
    Answer (On xs) base

structure Remaining (r : Rule) : Prop where
  six : Interrupt r 6 goal 12
  seven : Interrupt r 7 (Put goal 12) 52
  eight : Interrupt r 8 (Put (Put goal 12) 52) 64
  nine : Ninth r

variable {xs : List Cell} {r : Rule} {o : Marks} {q : Cell} {n : Nat}

set_option maxHeartbeats 2000000 in
theorem ready (clean : Clean xs) : Threat.Ready (On xs) base threats := by
  have vacant {p} (inside : p ∈ region) (off : ¬ base p) : Free (On xs) base p :=
    ⟨clean p inside,off⟩
  refine ⟨vacant (by decide) (by unfold base On origin; decide),
    vacant (by decide) (by unfold base On origin; decide),by decide,?_,
    by unfold Threat.Off; decide,by unfold Threat.Off; decide,?_⟩
  · exact ⟨[0,6,12,18,24],by decide +kernel,by unfold Put base On origin; decide⟩
  refine ⟨vacant (by decide) (by unfold base On origin; decide),
    vacant (by decide) (by unfold base On origin; decide),by decide,?_,
    by unfold Threat.Off; decide,by unfold Threat.Off; decide,?_⟩
  · exact ⟨[24,44,64,84,104],by decide +kernel,by unfold Put base On origin; decide⟩
  refine ⟨vacant (by decide) (by unfold base On origin; decide),
    vacant (by decide) (by unfold base On origin; decide),by decide,?_,
    by unfold Threat.Off; decide,by unfold Threat.Off; decide,trivial⟩
  exact ⟨[0,26,52,78,104],by decide +kernel,by unfold Put base On origin; decide⟩

private theorem forward (fallback : Interrupt r n o q) (member : q ∈ region) (out : ¬ o q)
    (s : CenterSet o xs) (size : xs.length = n) (one : Single (On xs) o)
    (past : n = 6 ∨ Previous r n xs o)
    (next : CenterSet (Put o q) xs → Clean xs → r.use n (On xs) (Put o q) →
      Safe (On xs) (Put o q)) :
    Answer (On xs) o := by
  by_cases normal : Clean xs ∧ r.use n (On xs) (Put o q)
  · have free := normal.1 q member
    exact .inr ⟨q,⟨free,out⟩,next (putSet s free) normal.1 normal.2⟩
  exact fallback xs s size one past normal

private theorem play (s : CenterSet o xs) (size : xs.length = n)
    (clean : Clean xs) (use : r.use n (On xs) o)
    (next : ∀ p, Free (On xs) o p → CenterSet o (p :: xs) → (p :: xs).length = n+1 →
      Single (On (p :: xs)) o → Previous r (n+1) (p :: xs) o → Answer (On (p :: xs)) o) :
    Safe (On xs) o := by
  apply Safe.of_step s.clear
  right
  intro p fp
  have now := (r.stable use).1 p fp
  have single := (r.stable use).2 p fp
  rw [put_on] at now single ⊢
  exact ⟨now,next p fp (extend s fp now) (by simp [size]) single ⟨p,xs,rfl,clean,fp,use⟩⟩

theorem final_stage (jobs : Ninth r) (s : CenterSet base xs) (size : xs.length = 8)
    (clean : Clean xs) (use : r.use 8 (On xs) base) : Safe (On xs) base := by
  by_cases first : Threat.All Threat.Standing (On xs) base threats
  · exact Threat.safe (ready clean) first
  apply play s size clean use
  intro p fp now len one _
  by_cases hit : Covers catalogue (On (p :: xs))
  · exact covered catalogue_ok hit
  by_cases projected : Clean (p :: xs) ∧ Threat.All Threat.Held (On (p :: xs)) base threats
  · exact Threat.answer (ready projected.1) projected.2
  exact jobs _ now len one ⟨p,xs,rfl,clean,fp,use,first⟩ hit projected

theorem main (jobs : Remaining r) : Main := by
  intro xs s len calm
  apply Safe.of_step s.clear
  right
  intro p fp
  have now := calm p fp
  rw [put_on] at now ⊢
  have size : (p :: xs).length = 6 := by simp [len]
  have single : Single (On (p :: xs)) goal := by
    intro i j a b
    exact gap_unique (xs := p :: xs) (fun _ m => m) (by omega)
      a.1.1 b.1.1 a.2 b.2 now
  refine ⟨now,forward jobs.six (by decide) (by unfold goal On; decide)
    (extend s fp now) size single (.inl rfl) ?_⟩
  intro s6 clean6 use6
  apply play s6 size clean6 use6
  intro _ _ s7 n7 one7 prior7
  apply forward jobs.seven (by decide) (by unfold Put goal On; decide) s7 n7 one7 (.inr prior7)
  intro b7 clean7 use7
  apply play b7 n7 clean7 use7
  intro _ _ s8 n8 one8 prior8
  apply forward jobs.eight (by decide) (by unfold Put goal On; decide) s8 n8 one8 (.inr prior8)
  intro b8 clean8 use8
  unfold goal at b8 use8 ⊢
  simp only [put_on] at b8 use8 ⊢
  exact final_stage jobs.nine b8 n8 clean8 use8

end Cube5.Burst

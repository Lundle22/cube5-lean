import Cube5.Strategy
import Cube5.Delay
import Cube5.Counter

namespace Cube5.Threat

abbrev Predicate := Marks → Marks → Prop
abbrev Pairs := List (Cell × Cell)

def Reply (defense : Predicate) (x o : Marks) : Prop :=
  ¬ Win x ∧ ((∀ q, ¬ Free x o q) ∨ ∃ q, Free x o q ∧ defense x (Put o q))

def Step (defense : Predicate) (x o : Marks) : Prop :=
  ¬ Win x ∧ ∀ p, Free x o p → Reply defense (Put x p) o

/-- A defense that still works if O is required to play past its own win. -/
def Standing (x o : Marks) : Prop :=
  ∃ defense : Predicate, defense x o ∧ ∀ a b, defense a b → Step defense a b

abbrev Held := Reply Standing

variable {x o : Marks} {a b p q : Cell} {ts : Pairs} {D : Predicate}

theorem Standing.step (s : Standing x o) : Step Standing x o := by
  obtain ⟨d,h,closed⟩ := s
  obtain ⟨clear,step⟩ := closed _ _ h
  refine ⟨clear,?_⟩
  intro p fp
  obtain ⟨now,full | ⟨q,fq,next⟩⟩ := step p fp
  · exact ⟨now,.inl full⟩
  exact ⟨now,.inr ⟨q,fq,d,next,closed⟩⟩

def Wider (d : Predicate) (x o : Marks) := ∃ b, d x b ∧ ∀ i, b i → o i

theorem Standing.of_wider (d : Predicate) (base : Wider d x o)
    (closed : ∀ a b, d a b → Step (Wider d) a b) : Standing x o := by
  refine ⟨Wider d,base,?_⟩
  rintro a b ⟨v,defend,more⟩
  obtain ⟨clear,step⟩ := closed a v defend
  refine ⟨clear,?_⟩
  intro p fp
  obtain ⟨now,answers⟩ := step p ⟨fp.1,fun t => fp.2 (more p t)⟩
  refine ⟨now,?_⟩
  by_cases room : ∃ r, Free (Put a p) b r
  · obtain ⟨r,fr⟩ := room
    obtain full | ⟨q,fq,u,next,sub⟩ := answers
    · exact (full r ⟨fr.1,fun t => fr.2 (more r t)⟩).elim
    by_cases hit : b q
    · refine .inr ⟨r,fr,u,next,?_⟩
      exact fun i t => .inr ((sub i t).elim (fun e => e.symm ▸ hit) (more i))
    exact .inr ⟨q,⟨fq.1,hit⟩,u,next,fun i t => (sub i t).imp_right (more i)⟩
  exact .inl (fun i fi => room ⟨i,fi⟩)

theorem Standing.more_defense {b : Marks} (s : Standing x o) (more : ∀ i, o i → b i) :
    Standing x b := by
  refine Standing.of_wider Standing ⟨o,s,more⟩ ?_
  intro a c d
  refine ⟨d.step.1,?_⟩
  intro p fp
  obtain ⟨now,full | ⟨q,fq,next⟩⟩ := d.step.2 p fp
  · exact ⟨now,.inl full⟩
  exact ⟨now,.inr ⟨q,fq,_,next,fun _ t => t⟩⟩

theorem Standing.safe (s : Standing x o) : Safe x o := by
  intro n
  induction n generalizing x o with
  | zero => exact s.step.1
  | succ n ih =>
    refine ⟨s.step.1,.inr ?_⟩
    intro p fp
    obtain ⟨now,full | ⟨q,fq,next⟩⟩ := s.step.2 p fp
    · exact ⟨now,.inl full⟩
    exact ⟨now,.inr ⟨q,fq,ih next⟩⟩

theorem Reply.answer (s : Held x o) : Delay.Answer x o := by
  rcases s.2 with full | ⟨q,fq,next⟩
  · exact .inl full
  exact .inr ⟨q,fq,next.safe⟩

theorem Reply.forced (s : Held x o) (fp : Free x o p) (w : Win (Put x p)) :
    Standing x (Put o p) := by
  obtain full | ⟨q,fq,next⟩ := s.2
  · exact (full p fp).elim
  by_cases eq : p = q
  · rwa [eq]
  exact ((next.step.2 p ⟨fp.1,fun h => h.elim eq fp.2⟩).1 w).elim

def Off (p : Cell) (ts : Pairs) : Prop := ∀ e ∈ ts, p ≠ e.1 ∧ p ≠ e.2

def Ready (x o : Marks) : Pairs → Prop
  | [] => True
  | (u,v) :: tail =>
    Free x o u ∧ Free x o v ∧ u ≠ v ∧ Win (Put (Put o u) v) ∧
    Off u tail ∧ Off v tail ∧ Ready x o tail

/-- Every simultaneous assignment of exactly one endpoint to X and
    the other to O has the indicated defense. -/
def All (d : Predicate) (x o : Marks) : Pairs → Prop
  | [] => d x o
  | (u,v) :: tail =>
    All d (Put x u) (Put o v) tail ∧ All d (Put x v) (Put o u) tail

theorem off_cons : Off p ((a,b) :: ts) ↔ p ≠ a ∧ p ≠ b ∧ Off p ts := by
  simp [Off,and_assoc]

theorem switch (x : Marks) (a b : Cell) : Put (Put x a) b = Put (Put x b) a := by
  funext i
  exact propext or_left_comm

private theorem advance {m n : Marks} (ready : Ready x o ts)
    (free : ∀ i, Free x o i → ¬ Off i ts → Free m n i) (more : ∀ i, o i → n i) :
    Ready m n ts := by
  induction ts with
  | nil => trivial
  | cons e ts ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨fa,fb,ne,win,ah,bh,tail⟩ := ready
    refine ⟨free _ fa (fun h => (off_cons.mp h).1 rfl),
      free _ fb (fun h => (off_cons.mp h).2.1 rfl),ne,
      win_mono (fun i h => h.imp_right (Or.imp_right (more i))) win,ah,bh,
      ih tail ?_⟩
    exact fun i fi hit => free i fi (fun h => hit (off_cons.mp h).2.2)

private theorem avoid (out : Off p ts) (hit : ¬ Off q ts) : q ≠ p :=
  fun eq => hit (eq.symm ▸ out)

theorem Ready.xmove (ready : Ready x o ts) (out : Off p ts) :
    Ready (Put x p) o ts :=
  advance ready (fun _ f h => ⟨fun t => t.elim (avoid out h) f.1,f.2⟩) (fun _ t => t)

theorem Ready.omove (ready : Ready x o ts) (out : Off p ts) :
    Ready x (Put o p) ts :=
  advance ready (fun _ f h => ⟨f.1,fun t => t.elim (avoid out h) f.2⟩) (fun _ t => .inr t)

theorem All.clear (h : All D x o ts) (no : ∀ {u v}, D u v → ¬ Win u) : ¬ Win x := by
  induction ts generalizing x o with
  | nil => exact no h
  | cons e ts ih =>
    obtain ⟨a,b⟩ := e
    exact fun w => ih h.1 (win_mono (fun _ t => .inr t) w)

theorem All.play (h : All Standing x o ts) (fp : Free x o p) (out : Off p ts) :
    All Held (Put x p) o ts := by
  induction ts generalizing x o with
  | nil => exact Standing.step h |>.2 p fp
  | cons e ts ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨na,nb,tail⟩ := off_cons.mp out
    constructor
    · rw [switch]
      exact ih h.1 ⟨fun t => t.elim na fp.1,fun t => t.elim nb fp.2⟩ tail
    · rw [switch]
      exact ih h.2 ⟨fun t => t.elim nb fp.1,fun t => t.elim na fp.2⟩ tail

theorem All.block (h : All Held x o ts) (fp : Free x o p) (w : Win (Put x p)) :
    Off p ts ∧ All Standing x (Put o p) ts := by
  induction ts generalizing x o with
  | nil => exact ⟨by simp [Off],Reply.forced h fp w⟩
  | cons e ts ih =>
    obtain ⟨a,b⟩ := e
    have na : p ≠ a := fun eq => h.1.clear (fun t => t.1) (eq ▸ w)
    have nb : p ≠ b := fun eq => h.2.clear (fun t => t.1) (eq ▸ w)
    have u := ih h.1 ⟨fun t => t.elim na fp.1,fun t => t.elim nb fp.2⟩
      (by rw [switch]; exact win_mono (fun _ t => .inr t) w)
    have v := ih h.2 ⟨fun t => t.elim nb fp.1,fun t => t.elim na fp.2⟩
      (by rw [switch]; exact win_mono (fun _ t => .inr t) w)
    exact ⟨off_cons.mpr ⟨na,nb,u.1⟩,
      by constructor <;> rw [switch o] <;> first | exact u.2 | exact v.2⟩


private theorem absent {m n : Marks} {rest : Pairs} (ok : Ready m n rest) (marked : m a) :
    Off a rest := by
  induction rest with
  | nil => simp [Off]
  | cons e rest ih =>
    obtain ⟨i,j⟩ := e
    exact off_cons.mpr ⟨fun e => ok.1.1 (e ▸ marked),
      fun e => ok.2.1.1 (e ▸ marked),ih ok.2.2.2.2.2.2⟩

private theorem peel (hit : ¬ Off p ts) :
    ∃ q rest, ∀ {x o : Marks}, Ready x o ts →
      Free (Put x p) o q ∧ Ready (Put x p) (Put o q) rest ∧
      ∀ {D : Predicate}, All D x o ts → All D (Put x p) (Put o q) rest := by
  induction ts with
  | nil => exact (hit (by simp [Off])).elim
  | cons e ts ih =>
    obtain ⟨a,b⟩ := e
    by_cases pa : p = a
    · subst a
      refine ⟨b,ts,?_⟩
      intro x o ready
      obtain ⟨_,fb,ne,_,u,v,tail⟩ := ready
      exact ⟨⟨fun t => t.elim (Ne.symm ne) fb.1,fb.2⟩,
        (tail.xmove u).omove v,fun h => h.1⟩
    by_cases pb : p = b
    · subst b
      refine ⟨a,ts,?_⟩
      intro x o ready
      obtain ⟨fa,_,ne,_,u,v,tail⟩ := ready
      exact ⟨⟨fun t => t.elim ne fa.1,fa.2⟩,(tail.xmove v).omove u,fun h => h.2⟩
    obtain ⟨q,rest,step⟩ := ih (fun t => hit (off_cons.mpr ⟨pa,pb,t⟩))
    refine ⟨q,(a,b) :: rest,?_⟩
    intro x o ready
    obtain ⟨fa,fb,ne,w,u,v,tail⟩ := ready
    obtain ⟨fq,tr,_⟩ := step tail
    obtain ⟨fq1,t1,h1⟩ := step ((tail.xmove u).omove v)
    obtain ⟨fq2,t2,h2⟩ := step ((tail.xmove v).omove u)
    have aq : a ≠ q := fun eq => fq2.2 (.inl eq.symm)
    have bq : b ≠ q := fun eq => fq1.2 (.inl eq.symm)
    refine ⟨fq,⟨⟨fun t => t.elim (Ne.symm pa) fa.1,fun t => t.elim aq fa.2⟩,
      ⟨fun t => t.elim (Ne.symm pb) fb.1,fun t => t.elim bq fb.2⟩,ne,
      win_mono (fun _ t => t.imp_right (Or.imp_right Or.inr)) w,
      absent t1 (.inr (.inl rfl)),absent t2 (.inr (.inl rfl)),tr⟩,?_⟩
    intro D h
    constructor
    · rw [switch x,switch o]
      exact h1 h.1
    · rw [switch x,switch o]
      exact h2 h.2


private def Valid (squares : List Cell) (x o : Marks) : Prop :=
  ∀ i, Free x o i → i ∈ squares

private theorem reduce {squares : List Cell} (cover : Valid squares x o)
    (_fp : Free x o p) :
    Valid (squares.erase p) (Put x p) o ∧ Valid (squares.erase p) x (Put o p) := by
  constructor
  · exact fun i fi => (List.mem_erase_of_ne (fun e => fi.1 (.inl e))).mpr
      (cover i ⟨fun a => fi.1 (.inr a),fi.2⟩)
  · exact fun i fi => (List.mem_erase_of_ne (fun e => fi.2 (.inl e))).mpr
      (cover i ⟨fi.1,fun b => fi.2 (.inr b)⟩)

private theorem removeO {squares : List Cell} (cover : Valid squares x o) :
    Valid squares x (Put o q) := fun i fi =>
  cover i ⟨fi.1,fun b => fi.2 (.inr b)⟩

private theorem both (n : Nat) (squares : List Cell) (bound : squares.length ≤ n)
    (cover : Valid squares x o) (ready : Ready x o ts) :
    (All Standing x o ts → Safe x o) ∧ (All Held x o ts → Delay.Answer x o) := by
  induction n generalizing squares x o ts with
  | zero =>
    have full : ∀ i, ¬ Free x o i := by
      have empty : squares = [] := List.length_eq_zero_iff.mp (by omega)
      exact fun i fi => by simpa [empty] using cover i fi
    exact ⟨fun h => Safe.of_step (h.clear (fun t => t.step.1))
      (.inr (fun i fi => (full i fi).elim)),fun _ => .inl full⟩
  | succ n ih =>
    have short {p} (fp : Free x o p) : (squares.erase p).length ≤ n := by
      rw [List.length_erase_of_mem (cover p fp)]
      omega
    constructor
    · intro h
      refine Safe.of_step (h.clear (fun t => t.step.1)) (.inr ?_)
      intro p fp
      have shrunk := (reduce cover fp).1
      by_cases out : Off p ts
      · have next := h.play fp out
        exact ⟨next.clear (fun t => t.1),
          (ih _ (short fp) shrunk (ready.xmove out)).2 next⟩
      obtain ⟨q,rest,pass⟩ := peel out
      obtain ⟨fq,ok,lifted⟩ := pass ready
      have next := lifted h
      exact ⟨next.clear (fun t => t.step.1),.inr ⟨q,fq,
        (ih _ (short fp) (removeO shrunk) ok).1 next⟩⟩
    · intro h
      by_cases gap : ∃ p, Free x o p ∧ Win (Put x p)
      · obtain ⟨p,fp,w⟩ := gap
        obtain ⟨out,next⟩ := h.block fp w
        exact .inr ⟨p,fp,(ih _ (short fp) (reduce cover fp).2 (ready.omove out)).1 next⟩
      cases ts with
      | nil => exact Reply.answer h
      | cons e ts =>
        obtain ⟨a,b⟩ := e
        obtain ⟨fa,fb,ne,w,u,v,tail⟩ := ready
        have target : Free x (Put o a) b := ⟨fb.1,fun t => t.elim (Ne.symm ne) fb.2⟩
        have calm : ∀ p, Free x (Put o a) p → ¬ Win (Put x p) :=
          fun p fp win => gap ⟨p,⟨fp.1,fun t => fp.2 (.inr t)⟩,win⟩
        refine .inr ⟨a,fa,Safe.of_step (h.clear (fun t => t.1)) (.inr ?_)⟩
        intro p fp
        by_cases eq : p = b
        · subst p
          exact ⟨calm b fp,(ih _ (short fb) (removeO (reduce cover fb).1)
            ((tail.xmove v).omove u)).2 h.2⟩
        obtain ⟨now,legal,_,safe⟩ := Counter.deviation calm target w fp eq
        exact ⟨now,.inr ⟨b,legal,safe⟩⟩

theorem safe (ready : Ready x o ts) (s : All Standing x o ts) : Safe x o :=
  (both 125 (List.finRange 125) (by simp) (fun i _ => in_board i) ready).1 s

theorem answer (ready : Ready x o ts) (s : All Held x o ts) : Delay.Answer x o :=
  (both 125 (List.finRange 125) (by simp) (fun i _ => in_board i) ready).2 s

end Cube5.Threat

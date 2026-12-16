import Cube5.CenterTriangleCore
import Cube5.Book

namespace Cube5.CenterPush
open CenterTriangle Delay Book

def Single (x o : Marks) : Prop := ∀ p q, Gap x o p → Gap x o q → p = q

/-- A quiet position with no fork on the immediately following X move. -/
def Stable (x o : Marks) : Prop :=
  Quiet x o ∧ ∀ p, Free x o p → Single (Put x p) o

/-- A certificate may exclude further positions for an earlier tactical reply. -/
structure Rule where
  use : Nat → Marks → Marks → Prop
  stable : ∀ {n x o}, use n x o → Stable x o
  map : ∀ {n x o f g}, LineAutomorphism f g → use n x o → use n (x ∘ f) (o ∘ f)

theorem Single.map {x o : Marks} {f g : Cell → Cell} (s : Single x o)
    (u : LineAutomorphism f g) : Single (x ∘ f) (o ∘ f) := by
  intro p q hp hq
  have move {i} (m : Gap (x ∘ f) (o ∘ f) i) : Gap x o (f i) := by
    refine ⟨m.1,?_⟩
    have w := m.2
    rwa [u.put,u.win] at w
  simpa only [u.left] using congrArg g (s _ _ (move hp) (move hq))

def basic : Rule where
  use := fun _ => Stable
  stable := id
  map := by
    intro _ x o f g u s
    constructor
    · intro p hp
      rw [u.put,u.win]
      exact s.1 (f p) hp
    · intro p hp
      rw [u.put]
      exact (s.2 (f p) hp).map u

/-- Test ordinary play out to a chosen X move, including all O replies. -/
def horizon (target : Nat) : Rule where
  use := fun n x o => Stable x o ∧ Survive (target - n) x o
  stable := And.left
  map := fun u h => ⟨basic.map (n := 0) u h.1,h.2.relabel u⟩

/-- Exclude impossible rescue boards. From O7 onward the preceding board
    must have passed the rule before X played its next mark. -/
def Reached (r : Rule) (n : Nat) (x o : Marks) : Prop :=
  n = 6 ∨ ∃ y p, r.use (n-1) y o ∧ Free y o p ∧ Put y p = x

theorem Reached.map {r : Rule} {n : Nat} {x o : Marks} {f g : Cell → Cell}
    (h : Reached r n x o) (u : LineAutomorphism f g) :
    Reached r n (x ∘ f) (o ∘ f) := by
  rcases h with six | ⟨y,p,was,free,rfl⟩
  · exact .inl six
  · refine .inr ⟨y ∘ f,g p,r.map u was,?_,?_⟩
    · simpa only [Free,Function.comp_apply,u.right] using free
    rw [u.put,u.right]

abbrev board (a b c : Cell) := Put (Put (Put goal a) b) c

/-- Stop at O6, O7 or O8 if the default move would violate the rule. -/
def Rescue (r : Rule) (n : Nat) (o : Marks) (p : Cell) : Prop :=
  ∀ xs, CenterSet o xs → xs.length = n → Single (On xs) o → Reached r n (On xs) o →
    Free (On xs) o p → ¬ r.use n (On xs) (Put o p) → Answer (On xs) o

def Finish (r : Rule) (a b c : Cell) : Prop :=
  ∀ xs, CenterSet (board a b c) xs → xs.length = 8 →
    r.use 8 (On xs) (board a b c) → Safe (On xs) (board a b c)

variable {r : Rule} {xs : List Cell} {o : Marks} {p : Cell} {n : Nat}

private theorem push (res : Rescue r n o p)
    (s : CenterSet o xs) (len : xs.length = n) (one : Single (On xs) o) (past : Reached r n (On xs) o)
    (free : Free (On xs) o p)
    (next : r.use n (On xs) (Put o p) → Safe (On xs) (Put o p)) : Answer (On xs) o := by
  by_cases fits : r.use n (On xs) (Put o p)
  · exact .inr ⟨p,free,next fits⟩
  exact res xs s len one past free fits

private theorem play (s : CenterSet o xs) (h : r.use n (On xs) o)
    (step : ∀ q, Free (On xs) o q → CenterSet o (q :: xs) →
      Single (On (q :: xs)) o → Answer (On (q :: xs)) o) : Safe (On xs) o := by
  apply Safe.of_step s.clear
  right
  intro q free
  have clear := (r.stable h).1 q free
  have one := (r.stable h).2 q free
  rw [put_on] at clear one ⊢
  exact ⟨clear,step q free (extend s free clear) one⟩

/-- Transport a whole stage, including the immediate tactical exception. -/
def Ready (r : Rule) (o : Marks) (n : Nat) (pool : List Cell) : Prop :=
  ∀ xs, CenterSet o xs → xs.length = n → Single (On xs) o → Reached r n (On xs) o →
    (∀ i ∈ pool, i ∉ xs) → Answer (On xs) o

theorem Ready.map {pool more : List Cell} {other : Marks} (h : Ready r o n pool)
    (ms : List CubeMove)
    (test : act ms 62 = 62 ∧ (∀ i : Cell, o i ↔ other (act ms i)) ∧
      ∀ i ∈ pool, act ms i ∈ more) : Ready r other n more := by
  obtain ⟨g,u⟩ := reversible ms
  intro xs s len one past fresh
  have same : o = other ∘ act ms := funext fun i => propext (test.2.1 i)
  subst o
  have mapped : CenterSet (other ∘ act ms) (xs.map g) := by
    refine ⟨?_,List.mem_map.mpr ⟨62,s.center,?_⟩,?_,?_⟩
    · apply List.pairwise_map.mpr
      exact s.distinct.imp (fun {i j} ne eq => ne (by simpa only [u.right] using congrArg (act ms) eq))
    · have eq := u.left 62
      rwa [test.1] at eq
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      simpa only [Function.comp_apply,u.right] using s.apart _ hi
    · rw [← on_map u.symm,u.win]
      exact s.clear
  have valid := one.map u
  rw [on_map u.symm] at valid
  have back : ∀ i ∈ pool, i ∉ xs.map g := by
    intro i hi hit
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hit
    have mem := test.2.2 _ hi
    rw [u.right] at mem
    exact fresh _ mem hj
  have hist := past.map u
  rw [on_map u.symm] at hist
  have ans := h _ mapped (by simpa using len) valid hist back
  rw [← on_map u.symm] at ans
  rcases ans with full | ⟨q,fq,hq⟩
  · left
    intro p hp
    apply full (g p)
    simpa only [Free,Function.comp_apply,u.right] using hp
  · right
    refine ⟨act ms q,fq,?_⟩
    rw [u.put] at hq
    have rev := hq.relabel u.symm
    have cancel (a : Marks) : (a ∘ act ms) ∘ g = a := by
      funext i
      simp only [Function.comp_apply,u.right]
    rwa [cancel,cancel] at rev

variable {a b c e f : Cell}

abbrev R6 (r : Rule) (a b c e f : Cell) := Ready r goal 6 [a,b,c,e,f]
abbrev R7 (r : Rule) (a b e f : Cell) := Ready r (Put goal a) 7 [b,e,f]
abbrev R8 (r : Rule) (a b e : Cell) := Ready r (Put (Put goal a) b) 8 [e]

theorem last (res : Rescue r 8 (Put (Put goal a) b) e)
    (fin : Finish r a b e) (free : ¬ Put (Put goal a) b e) : R8 r a b e := by
  intro xs s n one past fresh
  have out := fresh e (by simp)
  exact push res s n one past ⟨out,free⟩ (fin xs (putSet s out) n)

theorem second (res : Rescue r 7 (Put goal a) b)
    (left : R8 r a b e) (right : R8 r a b f)
    (ok : ¬ Put goal a b ∧ e ≠ f) : R7 r a b e f := by
  intro xs s n one past fresh
  have out := fresh b (by simp)
  refine push res s n one past ⟨out,ok.1⟩ fun fits => play (putSet s out) fits ?_
  intro q legal now uniq
  have hist : Reached r 8 (On (q :: xs)) (Put (Put goal a) b) :=
    .inr ⟨_,q,fits,legal,put_on _ _⟩
  by_cases h : e = q
  · apply right _ now (by simp [n]) uniq hist
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact fun m => (List.mem_cons.mp m).elim (fun eq => ok.2 (h.trans eq.symm)) (fresh _ (by simp))
  · apply left _ now (by simp [n]) uniq hist
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact fun m => (List.mem_cons.mp m).elim h (fresh _ (by simp))

theorem first (res : Rescue r 6 goal a)
    (lb : R7 r a b e f) (lc : R7 r a c e f) (le : R7 r a e b c) (lf : R7 r a f b c)
    (ok : ¬ goal a ∧ [b,c,e,f].Nodup) : R6 r a b c e f := by
  intro xs s n one past fresh
  have out := fresh a (by simp)
  refine push res s n one past ⟨out,ok.1⟩ fun fits => play (putSet s out) fits ?_
  intro q legal now uniq
  have hist : Reached r 7 (On (q :: xs)) (Put goal a) :=
    .inr ⟨_,q,fits,legal,put_on _ _⟩
  have useOne {pool : List Cell} (h : Ready r (Put goal a) 7 pool)
      (inc : pool ⊆ [a,b,c,e,f]) (miss : q ∉ pool) : Answer (On (q :: xs)) (Put goal a) := by
    apply h _ now (by simp [n]) uniq hist
    intro i hi
    exact fun m => (List.mem_cons.mp m).elim (fun eq => miss (eq ▸ hi)) (fresh i (inc hi))
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
  by_cases hit : q = b
  · subst q
    exact useOne lc (by simp) (by simp [ok])
  by_cases he : q = e
  · subst q
    exact useOne lf (by simp) (by simp [ok,hit,Ne.symm ok.2.2.1.1])
  by_cases hf : q = f
  · subst q
    exact useOne le (by simp) (by simp [ok,hit,he,Ne.symm ok.2.2.1.2])
  exact useOne lb (by simp) (by simp [hit,he,hf])

end Cube5.CenterPush

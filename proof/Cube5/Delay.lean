import Cube5.Game

/-!
The reference schedule is a tree of preference lists. Each list is selected by
the earlier O choices, ordered most recent first. X may take a preference before
O gets to it. A block played instead of that preference must be remembered.
-/

namespace Cube5.Delay

abbrev Order := List Cell → List Cell

def Board (start : Marks) : List Cell → Marks
  | [] => start
  | z :: t => Put (Board start t) z

/-- First available point of one preference list. -/
inductive First (a b : Marks) : List Cell → Cell → Prop
  | take {z zs} : Free a b z → First a b (z :: zs) z
  | skip {p z zs} : ¬ Free a b p → First a b zs z → First a b (p :: zs) z

variable {a b start actual : Marks} {p z h q : Cell} {t u : List Cell} {order : Order}

theorem First.free (f : First a b t z) : Free a b z := by
  induction f with
  | take hz => exact hz
  | skip _ _ ih => exact ih

theorem First.unique (f : First a b t z) (g : First a b t q) : z = q := by
  induction f with
  | take hz =>
    cases g with
    | take => rfl
    | skip hn => exact False.elim (hn hz)
  | skip hn _ ih =>
    cases g with
    | take hz => exact False.elim (hn hz)
    | skip _ g => exact ih g

/-- An extra X mark cannot make a skipped cell available. -/
theorem First.stays (f : First a b t z) (diff : p ≠ z) : First (Put a p) b t z := by
  induction f with
  | take hz =>
    exact .take ⟨fun hz' => hz'.elim (Ne.symm diff) hz.1, hz.2⟩
  | skip hn _ ih =>
    exact .skip (fun hp => hn ⟨fun ha => hp.1 (.inr ha), hp.2⟩) (ih diff)

/-- A complete history of reference choices for the current X set. -/
inductive Prefix (order : Order) (a start : Marks) : List Cell → Prop
  | empty : Prefix order a start []
  | next {t z} : Prefix order a start t →
      First a (Board start t) (order t) z → Prefix order a start (z :: t)

theorem Prefix.unique (f : Prefix order a start t) (g : Prefix order a start u)
    (len : t.length = u.length) : t = u := by
  induction f generalizing u with
  | empty =>
    cases g with
    | empty => rfl
    | next => cases len
  | next _ choice ih =>
    cases g with
    | empty => cases len
    | next earlier other =>
      have eq := ih earlier (Nat.succ.inj len)
      subst_vars
      rw [choice.unique other]

theorem Prefix.stays (f : Prefix order a start t) (hp : ¬ Board start t p) :
    Prefix order (Put a p) start t := by
  induction f with
  | empty => exact .empty
  | next _ choice ih =>
    exact .next (ih (fun hit => hp (.inr hit))) (choice.stays (fun eq => hp (.inl eq)))

def Gap (a b : Marks) (h : Cell) : Prop := Free a b h ∧ Win (Put a h)

def SoleGap (a b : Marks) (h : Cell) : Prop := Gap a b h ∧ ∀ q, Gap a b q → q = h

theorem SoleGap.block (sole : SoleGap a b h) (hp : Free a (Put b h) p) :
    ¬ Win (Put a p) := by
  intro win
  have eq := sole.2 p ⟨⟨hp.1, fun hit => hp.2 (.inr hit)⟩, win⟩
  exact hp.2 (.inl eq)

/-- At O's turn, O has either the entire reference or its last point replaced
    by a block. That block must still be a gap on the reference board. -/
inductive Position (a start : Marks) : List Cell → Marks → Prop
  | aligned {t} : Position a start t (Board start t)
  | delayed {t z h} : Gap a (Board start (z :: t)) h →
      Position a start (z :: t) (Put (Board start t) h)

theorem Position.of_quiet (pos : Position a start t actual)
    (quiet : ∀ i, ¬ Gap a (Board start t) i) : actual = Board start t := by
  cases pos with
  | aligned => rfl
  | delayed gap => exact False.elim (quiet _ gap)

/-- All earlier O choices survive even when the last preference is missing. -/
theorem Position.earlier (pos : Position a start (z :: t) actual)
    (hit : Board start t p) : actual p := by
  cases pos <;> exact .inr hit

private theorem catch_up (pre : Prefix order a start (z :: t))
    (gap : Gap a (Board start (z :: t)) h) :
    Free a (Put (Board start t) h) z ∧
      Put (Put (Board start t) h) z = Put (Board start (z :: t)) h := by
  cases pre with
  | next _ choice =>
    have diff : z ≠ h := fun eq => gap.1.2 (.inl eq.symm)
    refine ⟨⟨choice.free.1, fun hit => hit.elim diff choice.free.2⟩, ?_⟩
    funext i
    exact propext or_left_comm

/-- A winning reference gives a win now or a legal one-move finish. No
    assumption about the number of gaps is needed. -/
theorem Position.win (pre : Prefix order a start t) (pos : Position a start t actual)
    (won : Win (Board start t)) : Win actual ∨ ∃ q, Free a actual q ∧ Win (Put actual q) := by
  cases pos with
  | aligned => exact Or.inl won
  | @delayed t z h gap =>
    obtain ⟨free, eq⟩ := catch_up pre gap
    refine Or.inr ⟨z, free, ?_⟩
    rw [eq]
    exact win_mono (fun _ hit => Or.inr hit) won

/-- Both possible actual boards reach the same blocked reference by one legal
    reply. In the delayed case the reply is the still available preference. -/
theorem Position.transpose (pre : Prefix order a start t) (pos : Position a start t actual)
    (sole : SoleGap a (Board start t) h) :
    ∃ q, Free a actual q ∧ Put actual q = Put (Board start t) h := by
  cases pos with
  | aligned => exact ⟨h, sole.1.1, rfl⟩
  | @delayed t z old gap =>
    have eq := sole.2 old gap
    subst old
    exact ⟨z, catch_up pre gap⟩

/-- O's ordinary turn is determined before the next X move. -/
inductive Ordinary (order : Order) (a start : Marks) (t : List Cell) : Cell → Prop
  | prefer {z} : (∀ i, ¬ Gap a (Board start t) i) →
      First a (Board start t) (order t) z → Ordinary order a start t z
  | block {h} : SoleGap a (Board start t) h → Ordinary order a start t h

theorem Ordinary.reply (move : Ordinary order a start t h)
    (pre : Prefix order a start t) (pos : Position a start t actual) :
    ∃ q, Free a actual q ∧ Put actual q = Put (Board start t) h := by
  cases move with
  | prefer quiet choice =>
    rw [pos.of_quiet quiet]
    exact ⟨_, choice.free, rfl⟩
  | block sole => exact pos.transpose pre sole

theorem Ordinary.no_win (move : Ordinary order a start t h)
    (hp : Free a (Put (Board start t) h) p) : ¬ Win (Put a p) := by
  cases move with
  | prefer quiet _ =>
    exact fun win => quiet p ⟨⟨hp.1, fun hit => hp.2 (.inr hit)⟩, win⟩
  | block sole => exact sole.block hp

/-- Recompute the next slot after X chooses p. Even when p stole the old
    preference, the shorter prefix stays fixed. The new preference either
    absorbs the block or leaves it as a gap on the new reference. -/
theorem Ordinary.advance (move : Ordinary order a start t h)
    (pre : Prefix order a start t) (hp : Free a (Put (Board start t) h) p)
    (choice : First (Put a p) (Board start t) (order t) z) :
    Prefix order (Put a p) start (z :: t) ∧
    Position (Put a p) start (z :: t) (Put (Board start t) h) := by
  refine ⟨.next (pre.stays (fun hit => hp.2 (.inr hit))) choice, ?_⟩
  by_cases eq : h = z
  · subst z
    exact .aligned
  cases move with
  | prefer _ earlier =>
    have diff := fun e : p = _ => hp.2 (.inl e)
    exact False.elim (eq ((earlier.stays diff).unique choice))
  | block sole =>
    have gap := sole.1
    apply Position.delayed
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact fun hit => hit.elim (fun e => hp.2 (.inl e.symm)) gap.1.1
    · exact fun hit => hit.elim eq gap.1.2
    · exact win_mono (fun _ hit => hit.imp_right Or.inr) gap.2

/-- A separate defense at an O turn must work against every continuation. -/
def Answer (a b : Marks) : Prop :=
  (∀ q, ¬ Free a b q) ∨ ∃ q, Free a b q ∧ Safe a (Put b q)

/-- A finite schedule can hand off to a separate defense at any turn. The O
    choice is outside the quantifier over the next X move. The new reference
    slot is inside that quantifier, so X may have taken the old preference. -/
def Covered (order : Order) (start : Marks) : Nat → Marks → List Cell → Marks → Prop
  | 0, a, _, actual => Answer a actual
  | n + 1, a, t, actual => Answer a actual ∨ ∃ h, Ordinary order a start t h ∧
      (Win (Put (Board start t) h) ∨ ∀ p, Free a (Put (Board start t) h) p →
        Answer (Put a p) (Put (Board start t) h) ∨
        ∃ z, First (Put a p) (Board start t) (order t) z ∧
          Covered order start n (Put a p) (z :: t) (Put (Board start t) h))

theorem Covered.sound {n : Nat} (cover : Covered order start n a t actual)
    (pre : Prefix order a start t) (pos : Position a start t actual)
    (noWin : ¬ Win a) : Answer a actual := by
  induction n generalizing a t actual with
  | zero => exact cover
  | succ n ih =>
    rcases cover with done | ⟨h, move, steps⟩
    · exact done
    obtain ⟨q, legal, same⟩ := move.reply pre pos
    refine Or.inr ⟨q, legal, ?_⟩
    rw [same]
    apply Safe.of_step noWin
    rcases steps with won | next
    · exact Or.inl won
    right
    intro p hp
    have now := move.no_win hp
    refine ⟨now, ?_⟩
    rcases next p hp with done | ⟨z, choice, rest⟩
    · exact done
    obtain ⟨pre', pos'⟩ := move.advance pre hp choice
    exact ih rest pre' pos' now

/-- Start at any X turn with a fixed starting set of O marks. -/
theorem safe_of_covered {n : Nat} (noWin : ¬ Win a)
    (plans : ∀ p, Free a start p →
      ¬ Win (Put a p) ∧ Covered order start n (Put a p) [] start) :
    Safe a start := by
  apply Safe.of_step noWin
  right
  intro p hp
  obtain ⟨now, plan⟩ := plans p hp
  exact ⟨now, plan.sound .empty .aligned now⟩

end Cube5.Delay

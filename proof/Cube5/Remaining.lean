import Cube5.Reduction
import Cube5.TwinDelay
import Cube5.Outside

namespace Cube5

/-- A batch of previously certified O7 decisions. The two predicates describe
    actual ownership, so a different serialization gives the same position. -/
def FromBook (book : List (List Cell × List Cell)) (a b : Marks) : Prop :=
  ∃ entry ∈ book, a = On entry.1 ∧ b = On entry.2

def CheckedBook (book : List (List Cell × List Cell)) : Prop :=
  ∀ entry ∈ book, Delay.Answer (On entry.1) (On entry.2)

theorem CheckedBook.apply {book : List (List Cell × List Cell)} (ok : CheckedBook book)
    {a b : Marks} (seen : FromBook book a b) : Delay.Answer a b := by
  obtain ⟨entry, mem, rfl, rfl⟩ := seen
  exact ok _ mem

/-- The remaining game after O6. Every free X7 must be nonwinning.
    An O7 strategy is required here only outside the checked book. -/
def PendingSeven (book : List (List Cell × List Cell)) (a b : Marks) : Prop :=
  ¬ Win a ∧ (Win b ∨ ∀ p, Free a b p →
    ¬ Win (Put a p) ∧ (¬ FromBook book (Put a p) b → Delay.Answer (Put a p) b))

theorem PendingSeven.safe {book : List (List Cell × List Cell)} {a b : Marks}
    (next : PendingSeven book a b) (ok : CheckedBook book) : Safe a b := by
  apply Safe.of_step next.1
  rcases next.2 with won | step
  · exact .inl won
  right
  intro p hp
  obtain ⟨clear, cont⟩ := step p hp
  refine ⟨clear, ?_⟩
  by_cases hit : FromBook book (Put a p) b
  · exact ok.apply hit
  · exact cont hit

abbrev FiveMarks : Marks := Put MainFour 64

/-- Choose O6 before looking at X7. The case of an earlier compulsory
    block uses the exact board after that block. -/
def PendingMain (book : List (List Cell × List Cell)) : Prop :=
  ∀ xs, CenterSet FiveMarks xs →
    (xs.length = 5 → Quiet (On xs) FiveMarks → ∀ p, Free (On xs) FiveMarks p →
      ∃ q, Free (Put (On xs) p) FiveMarks q ∧
        PendingSeven book (Put (On xs) p) (Put FiveMarks q)) ∧
    (xs.length = 6 → ∀ h, Delay.SoleGap (On xs) FiveMarks h →
      PendingSeven book (On xs) (Put FiveMarks h))

theorem PendingMain.five {book : List (List Cell × List Cell)}
    (next : PendingMain book) (ok : CheckedBook book) : Five := by
  intro xs s
  obtain ⟨step, delayed⟩ := next xs s
  constructor
  · intro len quiet
    apply Safe.of_step s.clear
    right
    intro p hp
    obtain ⟨q, free, future⟩ := step len quiet p hp
    exact ⟨quiet p hp, .inr ⟨q, free, future.safe ok⟩⟩
  · exact fun size h sole => (delayed size h sole).safe ok

def TwinQuiet : Prop :=
  ∀ xs, CenterSet MainFour xs → 64 ∈ xs → 72 ∈ xs →
    xs.length = 5 → Quiet (On xs) MainFour → Twin.Defend (On xs) MainFour

theorem twins_of_cases (first : TwinQuiet) (later : Twin.Delayed) : Twin := by
  intro xs s x y
  exact ⟨first xs s x y, fun n _ gap => Twin.recover later s x y n gap⟩

structure Outstanding (book : List (List Cell × List Cell)) : Prop where
  main : PendingMain book
  twinQuiet : TwinQuiet
  twinDelayed : Twin.Delayed
  alternate : Four 41
  outside : Outside.Cases

theorem draw_with_book {book : List (List Cell × List Cell)}
    (ok : CheckedBook book) (rest : Outstanding book) : ∀ p, DrawAt p :=
  draw_of_remaining ⟨rest.main.five ok, twins_of_cases rest.twinQuiet rest.twinDelayed,
    rest.alternate, Outside.asEnterCases rest.outside⟩

end Cube5

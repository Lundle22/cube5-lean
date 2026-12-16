import Cube5.Root

namespace Cube5.PlayToDraw

/-- A rule sees its own marks first, then its opponent's marks. -/
abbrev Rule := Marks → Marks → Cell

/-- The rule can play second, or play first after any prescribed opening.
    The Boolean records whether the rule is on move. -/
inductive Reached (rule : Rule) : Bool → Marks → Marks → Prop
  | second : Reached rule false Vacant Vacant
  | first (p : Cell) : Reached rule false (One p) Vacant
  | opponent {a b : Marks} {p : Cell} :
      Reached rule false a b → ¬ Win a → ¬ Win b → Free a b p →
      Reached rule true a (Put b p)
  | reply {a b : Marks} :
      Reached rule true a b → ¬ Win a → ¬ Win b → Free a b (rule a b) →
      Reached rule false (Put a (rule a b)) b

/-- Whenever a move is available, the rule gives a legal one.
    Against every sequence of legal opposing moves the opponent never wins. -/
structure Nonlosing (rule : Rule) : Prop where
  legal : ∀ a b, (∃ p, Free a b p) → Free a b (rule a b)
  clear : ∀ {turn a b}, Reached rule turn a b → ¬ Win b

/-- A complete game, alternating the player to move after every legal mark.
    Both players must be winless at every prefix, and the board must end full. -/
def Drawn : Marks → Marks → List Cell → Prop
  | a, b, [] => ¬ Win a ∧ ¬ Win b ∧ ∀ p, ¬ Free a b p
  | a, b, p :: ps => ¬ Win a ∧ ¬ Win b ∧ Free a b p ∧ Drawn b (Put a p) ps

def play (rule : Rule) : Nat → Marks → Marks → List Cell
  | 0, _, _ => []
  | n + 1, a, b => rule a b :: play rule n b (Put a (rule a b))

/-- Both players use the same rule after the prescribed opening. -/
def moves (rule : Rule) (p : Cell) : List Cell := p :: play rule 124 Vacant (One p)

def Complete (rule : Rule) (p : Cell) : Prop :=
  (moves rule p).length = 125 ∧ (moves rule p).Nodup ∧
  (∀ q : Cell, q ∈ moves rule p) ∧ Drawn Vacant Vacant (moves rule p)

private def Guard (a b : Marks) (p : Cell) : Prop :=
  Free a b p ∧ Safe b (Put a p)

open Classical in
noncomputable def policy (a b : Marks) : Cell :=
  if h : ∃ p, Guard a b p then h.choose
  else if k : ∃ p, Free a b p then k.choose
  else 0

private theorem select {a b : Marks} (h : ∃ p, Guard a b p) : Guard a b (policy a b) := by
  unfold policy
  rw [dif_pos h]
  exact h.choose_spec

private theorem legal (a b : Marks) (h : ∃ p, Free a b p) : Free a b (policy a b) := by
  by_cases ok : ∃ p, Guard a b p
  · exact (select ok).1
  unfold policy
  rw [dif_neg ok, dif_pos h]
  exact h.choose_spec

private def Invariant : Bool → Marks → Marks → Prop
  | false, a, b => Safe b a
  | true, a, b => ¬ Win b ∧ ((∀ p, ¬ Free a b p) ∨ ∃ p, Guard a b p)

private theorem maintain (s : Safe Vacant Vacant) {turn a b}
    (h : Reached policy turn a b) : Invariant turn a b := by
  induction h with
  | second => exact s
  | first p => exact s.more_defense (fun _ h => False.elim h)
  | @opponent a b p _ clear _ h ih =>
    have old : Safe b a := ih
    obtain ⟨ok,full|⟨q,free,next⟩⟩ := old.step clear (p := p) h.symm
    · exact ⟨ok,.inl fun q hh => full q hh.symm⟩
    exact ⟨ok,.inr ⟨q,free.symm,next⟩⟩
  | @reply a b _ _ _ free ih =>
    rcases (show ¬ Win b ∧ ((∀ p, ¬ Free a b p) ∨ ∃ p, Guard a b p) from ih).2 with full|guard
    · exact (full _ free).elim
    exact (select guard).2

theorem guarantee (s : Safe Vacant Vacant) : Nonlosing policy := by
  refine ⟨legal,?_⟩
  intro turn a b h
  have ok := maintain s h
  cases turn
  · exact Safe.noWin ok
  · exact ok.1

private theorem reduced {a b : Marks} {xs : List Cell} (nd : xs.Nodup)
    (cells : ∀ q, q ∈ xs ↔ Free a b q) (p q : Cell) :
    q ∈ xs.erase p ↔ Free b (Put a p) q := by
  by_cases eq : q = p
  · subst q
    exact ⟨fun h => (nd.not_mem_erase h).elim,fun h => (h.2 (.inl rfl)).elim⟩
  rw [List.mem_erase_of_ne eq,cells]
  exact ⟨fun h => ⟨h.2,fun k => h.1 (k.resolve_left eq)⟩,
    fun h => ⟨fun k => h.2 (.inr k),h.1⟩⟩

private theorem fill {rule : Rule} (ok : Nonlosing rule) (n : Nat)
    {a b : Marks} (ours : Reached rule true a b) (theirs : Reached rule false b a)
    (xs : List Cell) (len : xs.length = n) (nd : xs.Nodup) (cells : ∀ q, q ∈ xs ↔ Free a b q) :
    (play rule n a b).Perm xs ∧ Drawn a b (play rule n a b) := by
  induction n generalizing a b xs with
  | zero =>
    have empty := List.length_eq_zero_iff.mp len
    subst xs
    exact ⟨.refl [],ok.clear theirs,ok.clear ours,fun q h =>
      List.not_mem_nil ((cells q).mpr h)⟩
  | succ n ih =>
    have wa := ok.clear theirs
    have wb := ok.clear ours
    have some : ∃ q, Free a b q := by
      cases xs with
      | nil => simp at len
      | cons q qs => exact ⟨q,(cells q).mp (by simp)⟩
    have move := ok.legal a b some
    have mem := (cells _).mpr move
    have smaller : (xs.erase (rule a b)).length = n := by
      rw [List.length_erase_of_mem mem,len]
      omega
    obtain ⟨perm,draw⟩ := ih (.opponent theirs wb wa move.symm) (.reply ours wa wb move)
      (xs.erase (rule a b)) smaller (nd.erase _) (reduced nd cells _)
    exact ⟨(perm.cons _).trans (List.perm_cons_erase mem).symm,wa,wb,move,draw⟩

private theorem board : (List.finRange 125).Nodup := by decide +kernel

/-- Any shared nonlosing rule fills the entire board with neither side winning. -/
theorem full {rule : Rule} (ok : Nonlosing rule) (p : Cell) : Complete rule p := by
  have mem := in_board p
  have len : ((List.finRange 125).erase p).length = 124 := by
    rw [List.length_erase_of_mem mem,List.length_finRange]
  have clear : ∀ q, q ∈ List.finRange 125 ↔ Free Vacant Vacant q :=
    fun q => ⟨fun _ => ⟨id,id⟩,fun _ => in_board q⟩
  have state : Reached rule true Vacant (One p) :=
    .opponent .second vacant_no_win vacant_no_win ⟨id,id⟩
  obtain ⟨perm,draw⟩ := fill ok 124 state (.first p) _ len (board.erase p) (reduced board clear p)
  have eq : (moves rule p).Perm (List.finRange 125) :=
    (perm.cons p).trans (List.perm_cons_erase mem).symm
  exact ⟨eq.length_eq.trans List.length_finRange,eq.symm.nodup board,
    fun q => eq.mem_iff.mpr (in_board q),vacant_no_win,vacant_no_win,⟨id,id⟩,draw⟩

theorem outcome (s : Safe Vacant Vacant) :
    ∃ rule : Rule, Nonlosing rule ∧ ∀ p, Complete rule p :=
  ⟨policy,guarantee s,full (guarantee s)⟩

end Cube5.PlayToDraw

#print axioms Cube5.PlayToDraw.outcome


import Cube5.Orbit

namespace Cube5.Exchange
open Orbit

/-- The cells outside the prescribed portion of the opening. -/
def extras (fixed xs : List Cell) : List Cell := xs.filter fun i => i ∉ fixed

theorem extra_length {fixed xs : List Cell}
    (fs : fixed.Nodup) (nd : xs.Nodup) (sub : fixed ⊆ xs) :
    (extras fixed xs).length + fixed.length = xs.length := by
  unfold extras
  induction fixed generalizing xs with
  | nil => simp
  | cons a tail ih =>
    have mem := sub List.mem_cons_self
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp fs
    have taken : tail ⊆ xs.erase a := by
      intro x hx
      exact nd.mem_erase_iff.mpr ⟨fun e => fresh (e ▸ hx),sub (List.mem_cons_of_mem a hx)⟩
    have prev := ih rest (nd.erase a) taken
    have eq := ((List.perm_cons_erase mem).filter (fun i => decide (i ∉ a :: tail))).length_eq
    have same : (xs.erase a).filter (fun i => decide (i ∉ a :: tail)) =
        (xs.erase a).filter (fun i => decide (i ∉ tail)) := by
      apply List.filter_congr
      intro i hi
      simp [(nd.mem_erase_iff.mp hi).1]
    rw [List.filter_cons_of_neg (by simp),same] at eq
    rw [List.length_erase_of_mem mem] at prev
    have pos := List.length_pos_of_mem mem
    rw [eq,List.length_cons]
    omega

structure Board (fixed : List Cell) (b : Marks) (n : Nat) (xs : List Cell) : Prop where
  size : xs.length = n + fixed.length
  distinct : xs.Nodup
  required : fixed ⊆ xs
  apart : ∀ i ∈ xs, ¬ b i
  quiet : Quiet (On xs) b

/-- Keep any position where the next X move could create a winning threat. -/
def Hot (a b : Marks) : Prop :=
  ∃ p, Free a b p ∧ ¬ Quiet (Put a p) b

def Sample (fixed : List Cell) (b : Marks) (n : Nat)
    (pick : List Cell → Prop) (xs : List Cell) : Prop :=
  Board fixed b n xs ∧ (Hot (On xs) b ∨ pick (extras fixed xs))

def Design (n : Nat) (pick : List Cell → Prop) : Prop :=
  ∀ ys : List Cell, ys.length = n + 1 → ∃ y ∈ ys, pick (ys.erase y)

theorem quiet_subset {xs : List Cell} {b : Marks} {y : Cell}
    (calm : Quiet (On xs) b) (clear : ¬ Win (On xs)) :
    Quiet (On (xs.erase y)) b := by
  intro p hp win
  by_cases old : p ∈ xs
  · apply clear
    exact win_mono (fun i hi => hi.elim (fun eq => eq.symm ▸ old) List.mem_of_mem_erase) win
  exact calm p ⟨old,hp.2⟩
    (win_mono (fun i hi => hi.imp_right List.mem_of_mem_erase) win)

/-- To defend the current board, wait for an actual X move. For this branch,
    replay the same enlarged X set from a covered predecessor. No earlier O
    choice is taken from the replay. -/
theorem replay {fixed : List Cell} {b : Marks} {n : Nat} {pick : List Cell → Prop}
    (book : ∀ ys, Board fixed b n ys → pick (extras fixed ys) → Safe (On ys) b)
    {xs : List Cell} (start : Board fixed b n xs) (clear : ¬ Win (On xs))
    (urgent : ∀ p, Free (On xs) b p → ¬ Win b → ¬ Quiet (Put (On xs) p) b →
      Delay.Answer (Put (On xs) p) b) :
    (∀ p ∉ fixed, ∃ y ∈ p :: extras fixed xs, pick ((p :: extras fixed xs).erase y)) →
    Safe (On xs) b := by
  intro choose
  apply Safe.of_step clear
  by_cases won : Win b
  · exact .inl won
  right
  intro p legal
  have noWin := start.quiet p legal
  by_cases calm : Quiet (Put (On xs) p) b
  case neg => exact ⟨noWin,urgent p legal won calm⟩
  rw [put_on] at noWin calm ⊢
  refine ⟨noWin,?_⟩
  have nd : (p :: xs).Nodup := List.nodup_cons.mpr ⟨legal.1,start.distinct⟩
  have sub : fixed ⊆ p :: xs := fun _ hi => List.mem_cons_of_mem p (start.required hi)
  have sep (i : Cell) (hi : i ∈ p :: xs) : ¬ b i := by
    rcases List.mem_cons.mp hi with rfl | old
    · exact legal.2
    · exact start.apart _ old
  have fresh : p ∉ fixed := fun hit => legal.1 (start.required hit)
  have selected : ∃ y ∈ extras fixed (p :: xs), pick ((extras fixed (p :: xs)).erase y) := by
    have eq : extras fixed (p :: xs) = p :: extras fixed xs :=
      List.filter_cons_of_pos (by simp [fresh])
    rw [eq]
    exact choose p fresh
  obtain ⟨y,mem,chosen⟩ := selected
  unfold extras at mem chosen
  rw [List.erase_filter] at chosen
  have used := (List.mem_filter.mp mem).1
  have free := of_decide_eq_true (List.mem_filter.mp mem).2
  have branch : Board fixed b n ((p :: xs).erase y) := by
    refine ⟨by rw [List.length_erase_of_mem used,List.length_cons,start.size]; omega,
      nd.erase y, ?_, fun i hi => sep _ (List.mem_of_mem_erase hi), quiet_subset calm noWin⟩
    intro i hi
    exact nd.mem_erase_iff.mpr ⟨fun eq => free (eq ▸ hi),sub hi⟩
  have before := book _ branch chosen
  have fy : Free (On ((p :: xs).erase y)) b y :=
    ⟨fun hit => (nd.mem_erase_iff.mp hit).1 rfl,sep _ used⟩
  have same : Put (On ((p :: xs).erase y)) y = On (p :: xs) := by
    rw [put_on]
    funext i
    exact propext (List.perm_cons_erase used).mem_iff.symm
  have reply := (before.step won fy).2
  rw [same] at reply
  exact reply

theorem coverAt {fixed : List Cell} {b : Marks} {n : Nat} {pick : List Cell → Prop}
    (book : Reduced (Sample fixed b n pick) b)
    {xs : List Cell} (start : Board fixed b n xs) (clear : ¬ Win (On xs)) :
    (∀ p ∉ fixed, ∃ y ∈ p :: extras fixed xs, pick ((p :: extras fixed xs).erase y)) →
    Safe (On xs) b := by
  intro choose
  by_cases hot : Hot (On xs) b
  · exact expand book xs ⟨start,.inl hot⟩
  exact replay (pick := pick) (fun ys step yes => expand book ys ⟨step,.inr yes⟩) start clear
    (fun p hp _ bad => False.elim (hot ⟨p,hp,bad⟩)) choose

theorem cover {fixed : List Cell} {b : Marks} {n : Nat} {pick : List Cell → Prop}
    (fs : fixed.Nodup) (design : Design n pick)
    (book : Reduced (Sample fixed b n pick) b)
    {xs : List Cell} (start : Board fixed b n xs) (clear : ¬ Win (On xs)) :
    Safe (On xs) b := by
  apply coverAt book start clear
  intro p _
  have length := extra_length fs start.distinct start.required
  rw [start.size] at length
  exact design (p :: extras fixed xs) (by rw [List.length_cons]; omega)

end Cube5.Exchange

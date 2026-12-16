import Cube5.Pairing

namespace Cube5.Hall

open Classical
noncomputable section

variable {α : Type}

/-- Number of entries satisfying a predicate. The universes used for matching
    are duplicate-free, so these numbers count distinct objects. -/
def count (xs : List α) (P : α → Prop) : Nat :=
    (xs.filter fun x => decide (P x)).length

private theorem consCount (x : α) (xs : List α) (P : α → Prop) :
    count (x :: xs) P = count xs P + if P x then 1 else 0 := by
    by_cases h : P x <;> simp [count, h]

private theorem mono {xs : List α} {P Q : α → Prop}
    (h : ∀ x ∈ xs, P x → Q x) : count xs P ≤ count xs Q := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
        have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        have head := h x (by simp)
        rw [consCount, consCount]
        split <;> split <;> first | omega | contradiction | solve_by_elim

private theorem modular (xs : List α) (P Q : α → Prop) :
    count xs (fun x => P x ∨ Q x) + count xs (fun x => P x ∧ Q x) =
        count xs P + count xs Q := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        rw [consCount, consCount, consCount, consCount]
        by_cases hp : P x <;> by_cases hq : Q x <;> simp only [hp, hq, or_true,
            true_or, false_or, and_true, true_and, and_false, false_and,
            if_true, if_false] <;> omega

private theorem loseOne (xs : List α) (P : α → Prop) (x : α) (nd : xs.Nodup) :
    count xs P ≤ count xs (fun y => P y ∧ y ≠ x) + 1 := by
    induction xs with
    | nil => exact Nat.le_succ _
    | cons y ys ih =>
        obtain ⟨absent, clean⟩ := List.nodup_cons.mp nd
        rw [consCount, consCount]
        by_cases eq : y = x
        · subst y
          have same : count ys P ≤ count ys (fun z => P z ∧ z ≠ x) := by
              apply mono
              intro z hz p
              exact ⟨p, fun e => absent (e ▸ hz)⟩
          split <;> split <;> omega
        · have tail := ih clean
          simp only [eq, ne_eq, not_false_eq_true, and_true] at tail ⊢
          omega

/-- The neighborhood of a selected set of rows. -/
def neighbors (rows : List α) (edge : α → Cell → Prop) (S : α → Prop) (x : Cell) : Prop :=
    ∃ i ∈ rows, S i ∧ edge i x

def Condition (rows : List α) (cells : List Cell) (edge : α → Cell → Prop) : Prop :=
    ∀ S, count rows S ≤ count cells (neighbors rows edge S)

private def Tight (rows : List α) (cells : List Cell) (edge : α → Cell → Prop)
    (S : α → Prop) : Prop :=
    count cells (neighbors rows edge S) = count rows S

variable {rows : List α} {cells : List Cell} {edge : α → Cell → Prop}
    {i : α} {S T : α → Prop}

/-- Under Hall's condition, two tight families have tight union. -/
private theorem tightUnion (h : Condition rows cells edge)
    (hs : Tight rows cells edge S) (ht : Tight rows cells edge T) :
    Tight rows cells edge (fun j => S j ∨ T j) := by
    have u : count cells (neighbors rows edge (fun j => S j ∨ T j)) ≤
        count cells (fun x => neighbors rows edge S x ∨ neighbors rows edge T x) := by
        apply mono
        rintro x _ ⟨j, hj, sel, adj⟩
        rcases sel with s | t
        · exact Or.inl ⟨j, hj, s, adj⟩
        · exact Or.inr ⟨j, hj, t, adj⟩
    have v : count cells (neighbors rows edge (fun j => S j ∧ T j)) ≤
        count cells (fun x => neighbors rows edge S x ∧ neighbors rows edge T x) := by
        apply mono
        rintro x _ ⟨j, hj, ⟨s, t⟩, adj⟩
        exact ⟨⟨j, hj, s, adj⟩, ⟨j, hj, t, adj⟩⟩
    have hu := h (fun j => S j ∨ T j)
    have hv := h (fun j => S j ∧ T j)
    have left := modular rows S T
    have right := modular cells (neighbors rows edge S) (neighbors rows edge T)
    unfold Tight at *
    omega

private theorem tailCondition (h : Condition (i :: rows) cells edge) (fresh : i ∉ rows) :
    Condition rows cells edge := by
    intro S
    apply Nat.le_trans _ (Nat.le_trans (h (fun j => S j ∧ j ≠ i)) _)
    · rw [consCount]
      apply Nat.le_add_right_of_le
      apply mono
      exact fun j hj s => ⟨s, fun e => fresh (e ▸ hj)⟩
    · apply mono
      rintro x _ ⟨j, hj, ⟨s, ne⟩, adj⟩
      exact ⟨j, (List.mem_cons.mp hj).resolve_left ne, s, adj⟩

/-- A cell can be indispensable only if some tight family needs it. -/
private theorem essential (h : Condition rows cells edge) (nd : cells.Nodup) (x : Cell)
    (bad : ¬ Condition rows cells (fun j y => edge j y ∧ y ≠ x)) :
    ∃ S, Tight rows cells edge S ∧ neighbors rows edge S x := by
    unfold Condition at bad
    obtain ⟨S, fail⟩ := not_forall.mp bad
    have rest : count cells (fun y => neighbors rows edge S y ∧ y ≠ x) ≤
        count cells (neighbors rows (fun j y => edge j y ∧ y ≠ x) S) := by
        apply mono
        rintro y _ ⟨⟨j, hj, s, adj⟩, ne⟩
        exact ⟨j, hj, s, adj, ne⟩
    have full := h S
    refine ⟨S, ?_, ?_⟩
    · have cost := loseOne cells (neighbors rows edge S) x nd
      unfold Tight
      omega
    · apply Classical.byContradiction
      intro absent
      apply fail
      apply Nat.le_trans full
      apply Nat.le_trans _ rest
      apply mono
      exact fun y _ hy => ⟨hy, fun eq => absent (eq ▸ hy)⟩

private theorem chooseHead (h : Condition (i :: rows) cells edge) (fresh : i ∉ rows)
    (nd : cells.Nodup) :
    ∃ x ∈ cells, edge i x ∧ Condition rows cells (fun j y => edge j y ∧ y ≠ x) := by
    have tail := tailCondition h fresh
    apply Classical.byContradiction
    intro stuck
    have collect (xs : List Cell) (sub : xs ⊆ cells) :
        ∃ S, Tight rows cells edge S ∧ ∀ x ∈ xs, edge i x → neighbors rows edge S x := by
        induction xs with
        | nil =>
            refine ⟨fun _ => False, ?_, by simp⟩
            have zero {β : Type} (ys : List β) : (ys.filter fun _ => false).length = 0 := by
                induction ys with
                | nil => rfl
                | cons y ys ih => simp [ih]
            simp [Tight, count, neighbors, zero]
        | cons x xs ih =>
            obtain ⟨S, tight, covers⟩ := ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
            by_cases adj : edge i x
            · have bad : ¬ Condition rows cells (fun j y => edge j y ∧ y ≠ x) :=
                  fun ok => stuck ⟨x, sub (by simp), adj, ok⟩
              obtain ⟨T, tight', j, hj, sel, conn⟩ := essential tail nd x bad
              refine ⟨_, tightUnion tail tight tight', ?_⟩
              intro y hy ey
              rcases List.mem_cons.mp hy with rfl | mem
              · exact ⟨j, hj, Or.inr sel, conn⟩
              · obtain ⟨k, hk, s, e⟩ := covers y mem ey
                exact ⟨k, hk, Or.inl s, e⟩
            · refine ⟨S, tight, ?_⟩
              intro y hy ey
              rcases List.mem_cons.mp hy with rfl | mem
              · exact False.elim (adj ey)
              · exact covers y mem ey
    obtain ⟨S, tight, covers⟩ := collect cells (fun _ hx => hx)
    have add := h (fun j => j = i ∨ S j)
    have inc : count rows S ≤ count rows (fun j => j = i ∨ S j) :=
        mono (fun _ _ sel => Or.inr sel)
    have cap : count cells (neighbors (i :: rows) edge (fun j => j = i ∨ S j)) ≤
        count cells (neighbors rows edge S) := by
        apply mono
        rintro x hx ⟨j, hj, sel, adj⟩
        by_cases eq : j = i
        · exact covers x hx (eq ▸ adj)
        · exact ⟨j, (List.mem_cons.mp hj).resolve_left eq, sel.resolve_left eq, adj⟩
    rw [consCount, if_pos (Or.inl rfl)] at add
    unfold Tight at tight
    omega

/-- Finite Hall marriage theorem for a list of slots and distinct cube cells. -/
theorem matching (h : Condition rows cells edge) (nr : rows.Nodup) (nc : cells.Nodup) :
    ∃ f : α → Cell, (∀ i ∈ rows, f i ∈ cells ∧ edge i (f i)) ∧
        ∀ i ∈ rows, ∀ j ∈ rows, f i = f j → i = j := by
    induction rows generalizing edge with
    | nil => exact ⟨fun _ => 0, by simp, by simp⟩
    | cons i rows ih =>
        obtain ⟨fresh, clean⟩ := List.nodup_cons.mp nr
        obtain ⟨x, hx, adj, rest⟩ := chooseHead h fresh nc
        obtain ⟨f, good, inj⟩ := ih rest clean
        let g := fun j => if j = i then x else f j
        have head : g i = x := if_pos rfl
        have tail : ∀ j ∈ rows, g j = f j :=
            fun j hj => if_neg (show j ≠ i from fun eq => fresh (eq ▸ hj))
        refine ⟨g, ?_, ?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | mem
          · rw [head]
            exact ⟨hx, adj⟩
          · rw [tail j mem]
            exact ⟨(good j mem).1, (good j mem).2.1⟩
        · intro j hj k hk eq
          rcases List.mem_cons.mp hj with rfl | mj <;>
            rcases List.mem_cons.mp hk with rfl | mk
          · rfl
          · rw [head, tail k mk] at eq
            exact False.elim ((good k mk).2.2 eq.symm)
          · rw [tail j mj, head] at eq
            exact False.elim ((good j mj).2.2 eq)
          · rw [tail j mj, tail k mk] at eq
            exact inj j mj k mk eq

/-- Make two distinguishable copies of each row. -/
def slots : List α → List (α × Bool)
    | [] => []
    | i :: is => (i, false) :: (i, true) :: slots is

private theorem inSlots (j : α) (b : Bool) :
    (j, b) ∈ slots rows ↔ j ∈ rows := by
    induction rows with
    | nil => simp [slots]
    | cons i rows ih =>
        cases b <;> simp [slots, ih]

private theorem cleanSlots (h : rows.Nodup) : (slots rows).Nodup := by
    induction rows with
    | nil => simp [slots]
    | cons i rows ih =>
        obtain ⟨fresh, tail⟩ := List.nodup_cons.mp h
        simp [slots, List.nodup_cons, inSlots, fresh, ih tail]

private theorem atMostTwice (S : α × Bool → Prop) :
    count (slots rows) S ≤
        2 * count rows (fun j => S (j, false) ∨ S (j, true)) := by
    induction rows with
    | nil => exact Nat.le_refl _
    | cons i rows ih =>
        rw [slots, consCount, consCount, consCount]
        by_cases hf : S (i, false) <;> by_cases ht : S (i, true) <;>
            simp only [hf, ht, or_true, true_or, false_or, if_true, if_false] <;> omega

/-- For every family of targets, their available cells outnumber the
    targets by a factor of at least two. -/
def Double (rows : List α) (cells : List Cell) (edge : α → Cell → Prop) : Prop :=
    ∀ S, 2 * count rows S ≤ count cells (neighbors rows edge S)

theorem twoCopies (h : Double rows cells edge) :
    Condition (slots rows) cells (fun i x => edge i.1 x) := by
    intro S
    apply Nat.le_trans (atMostTwice S)
    apply Nat.le_trans (h _)
    apply mono
    rintro x _ ⟨i, hi, hf | ht, adj⟩
    · exact ⟨(i, false), (inSlots _ _).mpr hi, hf, adj⟩
    · exact ⟨(i, true), (inSlots _ _).mpr hi, ht, adj⟩

/-- Every row gets a private pair. The same involution works for all rows,
    including when only one of the two cells is explicitly exhibited. -/
theorem disjointPairs (h : Double rows cells edge) (nr : rows.Nodup) (nc : cells.Nodup) :
    ∃ mate : Cell → Cell, ∀ i ∈ rows, ∃ x, edge i x ∧ edge i (mate x) ∧
        mate x ≠ x ∧ mate (mate x) = x := by
    obtain ⟨f, ok, inj⟩ := matching (twoCopies h) (cleanSlots nr) nc
    let used := fun x => ∃ j ∈ slots rows, f j = x
    let mate := fun x => if h : used x then
        let j := Classical.choose h
        f (j.1, !j.2)
        else x
    have flip (i : α) (hi : i ∈ rows) (b : Bool) :
        mate (f (i, b)) = f (i, !b) := by
        have mem := (inSlots i b).mpr hi
        have hx : used (f (i, b)) := ⟨(i, b), mem, rfl⟩
        have got := Classical.choose_spec hx
        have eq := inj _ got.1 _ mem got.2
        simp only [mate, dif_pos hx, eq]
    refine ⟨mate, ?_⟩
    intro i hi
    have hf := (inSlots i false).mpr hi
    have ht := (inSlots i true).mpr hi
    refine ⟨f (i, false), (ok _ hf).2, ?_⟩
    rw [flip i hi false]
    change edge i (f (i, true)) ∧ f (i, true) ≠ f (i, false) ∧
        mate (f (i, true)) = f (i, false)
    refine ⟨(ok _ ht).2, ?_, flip i hi true⟩
    intro eq
    have bad := inj _ ht _ hf eq
    cases bad

/-- The two-copy Hall test can be applied to the live lines of any position. -/
def Live (b : Marks) : List (List Cell) :=
    lines.filter fun l => decide (¬ ∃ p ∈ l, b p)

def Enough (a b : Marks) : Prop :=
    Double (Live b) (List.finRange 125) (fun l x => x ∈ l ∧ Free a b x)

theorem pairing {a b : Marks} (h : Enough a b) :
    ∃ mate, Paired mate a b := by
    have nr : (Live b).Nodup := lines_nodup.filter _
    have nc : (List.finRange 125).Nodup := by decide +kernel
    obtain ⟨mate, good⟩ := disjointPairs h nr nc
    refine ⟨mate, ?_⟩
    intro l hl
    by_cases blocked : ∃ p ∈ l, b p
    · exact Or.inl blocked
    have mem : l ∈ Live b := List.mem_filter.mpr ⟨hl, decide_eq_true blocked⟩
    obtain ⟨x, ⟨hx, fx⟩, ⟨hy, fy⟩, ne, back⟩ := good l mem
    exact Or.inr ⟨x, hx, hy, ne, back, fx, fy⟩

theorem safe {a b : Marks} (h : Enough a b) (separate : ∀ x, a x → ¬ b x) :
    Safe a b := by
    obtain ⟨_, pairs⟩ := pairing h
    exact pairs.safe separate

end
end Cube5.Hall

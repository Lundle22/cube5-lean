import Cube5.CenterPushTriangle

namespace Cube5.Triangle

/-- Equal tags make an ordinary slot private. Different tags give
    the two ends of the pair that resolves a collision. -/
structure Table where
  mate : Cell → Cell
  left : Cell → Cell
  right : Cell → Cell

variable {x o : Marks} {t : Table}

abbrev reserves (t : Table) (x o : Marks) (i j : Cell) : Prop :=
  i ≠ j ∧ t.mate i = j ∧ t.mate j = i ∧ Free x o i ∧ Free x o j

abbrev fits (t : Table) (x o : Marks) (i : Cell) (l : Row) : Prop :=
  Free x o i ∧ t.mate i = i ∧ i ≠ t.left i ∧
  (t.left i ∈ l ∨ t.right i ∈ l) ∧
  (t.left i = t.right i ∨ reserves t x o (t.left i) (t.right i))

def claim (t : Table) (x o : Marks) (i : Cell) (l : Row) : Prop :=
  l ∈ lines ∧ i ∈ l ∧ fits t x o i l ∧ ∃ j ∈ l, j ≠ i ∧ fits t x o j l

abbrev LineOK (t : Table) (x o : Marks) (l : Row) : Prop :=
  (∃ i ∈ l, o i) ∨ (∃ i ∈ l, t.mate i ∈ l ∧ reserves t x o i (t.mate i)) ∨
    ∃ i ∈ l, fits t x o i l ∧ ∃ j ∈ l, j ≠ i ∧ fits t x o j l

theorem of_table (apart : ∀ i, x i → ¬ o i)
    (check : ∀ l ∈ lines, LineOK t x o l) : Layout x o (reserves t x o) (claim t x o) := by
  constructor
  · exact apart
  · exact fun h => ⟨Ne.symm h.1,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩
  · exact fun h => h.1
  · exact fun a b => a.2.1.symm.trans b.2.1
  · exact fun h => h.2.2.2.1
  · exact fun h => h.1
  · exact fun h => h.2.1
  · exact fun h => h.2.2.1.1
  · exact fun h g => g.1 (h.2.2.1.2.1.symm.trans g.2.1)
  · rintro i l ⟨hl,hi,a,j,hj,ne,b⟩
    exact ⟨j,ne,hl,hj,b,i,hi,Ne.symm ne,a⟩
  · intro i
    by_cases link : reserves t x o (t.left i) (t.right i)
    · exact .inr ⟨_,_,link,fun _ a => a.2.2.1.2.2.2.1⟩
    have old {l} (h : claim t x o i l) : t.left i ∈ l := by
      have f := h.2.2.1
      have eq := f.2.2.2.2.resolve_right link
      exact f.2.2.2.1.elim id (fun z => eq.symm ▸ z)
    left
    intro l m a b
    apply Classical.byContradiction
    intro ne
    exact a.2.2.1.2.2.1 (lines_intersect_at_most_once a.1 b.1 ne a.2.1 b.2.1 (old a) (old b))
  · intro l hl
    rcases check l hl with hit | ⟨i,hi,hj,r⟩ | ⟨i,hi,a,b⟩
    · exact .inl hit
    · exact .inr (.inl ⟨i,hi,_,hj,r⟩)
    exact .inr (.inr ⟨i,hl,hi,a,b⟩)

def Valid (t : Table) (xs os : List Cell) :=
  (∀ i ∈ xs, i ∉ os) ∧ ∀ l ∈ lines, LineOK t (On xs) (On os) l

set_option synthInstance.maxSize 1000 in
instance (t : Table) (xs os : List Cell) : Decidable (Valid t xs os) := by
  unfold Valid LineOK fits reserves Free On
  infer_instance

def checked (t : Table) (xs os : List Cell) : Bool := decide (Valid t xs os)

theorem checked_safe {xs os : List Cell} (ok : checked t xs os = true) :
    Safe (On xs) (On os) := by
  unfold checked at ok
  exact (of_table (t := t) (x := On xs) (o := On os) (of_decide_eq_true ok).1 (of_decide_eq_true ok).2).safe

def decode (word : Nat) (p : Cell) : Cell :=
  ⟨((word >>> (7 * p.val)) % 128) % 125,Nat.mod_lt _ (by decide)⟩

noncomputable def packed (mate left right : Nat) : Table :=
  ⟨decode mate,decode left,decode right⟩

end Cube5.Triangle

import Cube5.Pairing

namespace Cube5

/-! A local game is a list of targets, each a subset of a winning line.
    The local attacker's goal is to claim every cell of any one target.
    An attacker move removes one cell from every target. The response deletes
    any target it hits. The same rule applies independently on disjoint supports. -/

abbrev Targets := List (List Cell)

def Uses (ts : Targets) (x : Cell) : Prop := ∃ t ∈ ts, x ∈ t

def Residual (ts : Targets) (p q : Cell) : Targets :=
    (ts.filter fun t => q ∉ t).map fun t => t.filter fun x => x ≠ p

def TwoHoles (ts : Targets) : Prop :=
    ∀ t ∈ ts, ∃ x ∈ t, ∃ y ∈ t, x ≠ y

/-- The valid local positions form an invariant. Both the attack and the
    response must be in the current support. No global game tree is assumed. -/
structure LocalRule where
    valid : Targets → Prop
    holes : ∀ ts, valid ts → TwoHoles ts
    reply : ∀ ts, valid ts → ∀ p, Uses ts p →
        ∃ q, q ≠ p ∧ Uses ts q ∧ valid (Residual ts p q)

def Guarded (ts : Targets) : Prop := ∃ rule : LocalRule, rule.valid ts

variable {ts : Targets} {p q x : Cell}

theorem Guarded.holes (h : Guarded ts) : TwoHoles ts := by
    obtain ⟨rule, ok⟩ := h
    exact rule.holes ts ok

theorem Guarded.reply (h : Guarded ts) (hp : Uses ts p) :
    ∃ q, q ≠ p ∧ Uses ts q ∧ Guarded (Residual ts p q) := by
    obtain ⟨rule, ok⟩ := h
    obtain ⟨q, ne, used, next⟩ := rule.reply ts ok p hp
    exact ⟨q, ne, used, rule, next⟩

/-- A local table can be certified one row at a time. -/
theorem Guarded.ofStep (holes : TwoHoles ts)
    (step : ∀ p, Uses ts p → ∃ q, q ≠ p ∧ Uses ts q ∧ Guarded (Residual ts p q)) :
    Guarded ts := by
    refine ⟨⟨fun us => us = ts ∨ Guarded us, ?_, ?_⟩, Or.inl rfl⟩
    · rintro us (rfl | h)
      · exact holes
      · exact h.holes
    · intro us h p hp
      have next : ∃ q, q ≠ p ∧ Uses us q ∧ Guarded (Residual us p q) := by
          rcases h with rfl | g
          · exact step p hp
          · exact g.reply hp
      obtain ⟨q, ne, used, ok⟩ := next
      exact ⟨q, ne, used, Or.inr ok⟩

theorem Guarded.empty : Guarded [] := by
    apply Guarded.ofStep
    · simp [TwoHoles]
    · simp [Uses]

theorem Guarded.single {t : List Cell} (room : TwoHoles [t]) : Guarded [t] := by
    refine Guarded.ofStep room ?_
    intro p _
    obtain ⟨x, hx, y, hy, ne⟩ := room t (by simp)
    obtain ⟨q, hq, qp⟩ : ∃ q ∈ t, q ≠ p := by
        by_cases eq : x = p
        · exact ⟨y, hy, eq ▸ Ne.symm ne⟩
        · exact ⟨x, hx, eq⟩
    refine ⟨q, qp, ⟨t, by simp, hq⟩, ?_⟩
    simpa [Residual, hq] using Guarded.empty

theorem Guarded.pair {x y : Cell} (ne : x ≠ y) : Guarded [[x, y]] := by
    apply Guarded.single
    intro t ht
    have eq : t = [x, y] := by simpa using ht
    subst t
    exact ⟨x, by simp, y, by simp, ne⟩

/-- Three shortened lines in the z = 0 plane share five cells. They cannot
    receive three disjoint pairs, but one response reduces them to one target.
    Reply at 4 against 0 or 8, and at 0 against 4, 6 or 12. -/
theorem Guarded.triangle : Guarded [[0, 4], [0, 6, 12], [4, 8, 12]] := by
    let targets : Targets := [[0, 4], [0, 6, 12], [4, 8, 12]]
    let reply := fun p : Cell => if p = 0 ∨ p = 8 then (4 : Cell) else 0
    have checked : ∀ p, Uses targets p → reply p ≠ p ∧ Uses targets (reply p) ∧
        ∃ t ∈ Residual targets p (reply p),
            Residual targets p (reply p) = [t] ∧ TwoHoles [t] := by
        unfold Uses TwoHoles
        decide +kernel
    refine Guarded.ofStep (by unfold TwoHoles; decide +kernel) ?_
    intro p hp
    obtain ⟨ne, used, t, _, eq, room⟩ := checked p hp
    refine ⟨reply p, ne, used, ?_⟩
    change Guarded (Residual targets p (reply p))
    rw [eq]
    exact Guarded.single room

private theorem Uses.residual (h : Uses (Residual ts p q) x) : x ≠ p ∧ Uses ts x := by
    obtain ⟨u, hu, hx⟩ := h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    obtain ⟨inT, ne⟩ := List.mem_filter.mp hx
    exact ⟨of_decide_eq_true ne, t, (List.mem_filter.mp ht).1, inT⟩

private theorem survives {t : List Cell} (ht : t ∈ ts) (missed : q ∉ t) :
    ∃ u ∈ Residual ts p q, u ⊆ t := by
    refine ⟨t.filter fun x => x ≠ p, List.mem_map.mpr ⟨t, ?_, rfl⟩, ?_⟩
    · exact List.mem_filter.mpr ⟨ht, decide_eq_true missed⟩
    · exact fun _ hx => (List.mem_filter.mp hx).1

/-- A defender mark on a reserved cell is harmless. The local game can
    ignore that mark until its strategy actually calls for it. -/
structure LocalCover {ι : Type} (games : ι → Targets) (a b : Marks) : Prop where
    separate : ∀ x, a x → ¬ b x
    guarded : ∀ i, Guarded (games i)
    untaken : ∀ i x, Uses (games i) x → ¬ a x
    disjoint : ∀ i j x, Uses (games i) x → Uses (games j) x → i = j
    cover : ∀ l ∈ lines, (∃ x ∈ l, b x) ∨
        ∃ i, ∃ t ∈ games i, t ⊆ l

namespace LocalCover

variable {ι : Type} {games : ι → Targets} {a b : Marks}

private theorem protectedLines (h : LocalCover games a b) {attack : Marks}
    (blocked : ∀ x, b x → ¬ attack x)
    (atMostOne : ∀ i x y, Uses (games i) x → Uses (games i) y →
        attack x → attack y → x = y) : ¬ Win attack := by
    rintro ⟨l, hl, filled⟩
    rcases h.cover l hl with ⟨z, hz, owned⟩ | ⟨i, t, ht, sub⟩
    · exact blocked z owned (filled z hz)
    obtain ⟨x, hx, y, hy, ne⟩ := (h.guarded i).holes t ht
    exact ne (atMostOne i x y ⟨t, ht, hx⟩ ⟨t, ht, hy⟩
        (filled _ (sub hx)) (filled _ (sub hy)))

theorem noWin (h : LocalCover games a b) : ¬ Win a := by
    apply h.protectedLines (fun z bz az => h.separate z az bz)
    intro i z _ hz _ az _
    exact False.elim (h.untaken i z hz az)

theorem noWinAfter (h : LocalCover games a b) (hp : Free a b p) :
    ¬ Win (Put a p) := by
    apply h.protectedLines
    · intro z bz az
      rcases az with rfl | old
      · exact hp.2 bz
      · exact h.separate z old bz
    · intro i x y hx hy ax ay
      have xp := ax.resolve_right (h.untaken i x hx)
      have yp := ay.resolve_right (h.untaken i y hy)
      exact xp.trans yp.symm

private theorem update (h : LocalCover games a b) (hp : Free a b p)
    {r : Cell} (hr : Free (Put a p) b r) {next : ι → Targets}
    (ok : ∀ i, Guarded (next i))
    (shrinks : ∀ i x, Uses (next i) x → x ≠ p ∧ Uses (games i) x)
    (preserved : ∀ i t, t ∈ games i →
        (∃ x ∈ t, Put b r x) ∨ ∃ u ∈ next i, u ⊆ t) :
    LocalCover next (Put a p) (Put b r) := by
    constructor
    · intro z az bz
      rcases bz with rfl | old
      · exact hr.1 az
      rcases az with rfl | taken
      · exact hp.2 old
      · exact h.separate z taken old
    · exact ok
    · intro i z hz
      obtain ⟨ne, old⟩ := shrinks i z hz
      exact fun t => t.elim ne (h.untaken i z old)
    · intro i j z hi hj
      exact h.disjoint i j z (shrinks i z hi).2 (shrinks j z hj).2
    · intro l hl
      rcases h.cover l hl with ⟨z, hz, owned⟩ | ⟨i, t, ht, sub⟩
      · exact Or.inl ⟨z, hz, Or.inr owned⟩
      rcases preserved i t ht with ⟨z, hz, owned⟩ | ⟨u, hu, inside⟩
      · exact Or.inl ⟨z, sub hz, owned⟩
      · exact Or.inr ⟨i, u, hu, fun _ hx => sub (inside hx)⟩

/-- Attack outside all supports, or advance exactly one local game.
    When the requested reply is already ours, spend the move anywhere free. -/
theorem respond (h : LocalCover games a b) (hp : Free a b p)
    (available : ∃ s, Free (Put a p) b s) :
    ∃ r, Free (Put a p) b r ∧ ∃ next : ι → Targets, LocalCover next (Put a p) (Put b r) := by
    classical
    obtain ⟨s, hs⟩ := available
    by_cases hit : ∃ i, Uses (games i) p
    · obtain ⟨i, hi⟩ := hit
      obtain ⟨q, ne, hq, valid⟩ := (h.guarded i).reply hi
      obtain ⟨r, hr, claimed⟩ : ∃ r, Free (Put a p) b r ∧ Put b r q := by
          by_cases owned : b q
          · exact ⟨s, hs, Or.inr owned⟩
          · exact ⟨q, ⟨fun t => t.elim ne (h.untaken i q hq), owned⟩, Or.inl rfl⟩
      let next := fun j => if j = i then Residual (games i) p q else games j
      refine ⟨r, hr, next, h.update hp hr ?_ ?_ ?_⟩
      · intro j
        by_cases eq : j = i
        · simpa [next, eq] using valid
        · simpa [next, eq] using h.guarded j
      · intro j z hz
        by_cases eq : j = i
        · subst j
          simp only [next, if_true] at hz
          exact hz.residual
        · simp only [next, if_neg eq] at hz
          refine ⟨?_, hz⟩
          rintro rfl
          exact eq (h.disjoint j i _ hz hi)
      · intro j t ht
        by_cases eq : j = i
        · subst j
          by_cases touched : q ∈ t
          · exact Or.inl ⟨q, touched, claimed⟩
          · right
            simp only [next, if_true]
            exact survives ht touched
        · right
          simp only [next, if_neg eq]
          exact ⟨t, ht, fun _ hx => hx⟩
    · refine ⟨s, hs, games, h.update hp hs h.guarded ?_ ?_⟩
      · intro i z hz
        refine ⟨?_, hz⟩
        rintro rfl
        exact hit ⟨i, hz⟩
      · exact fun _ t ht => Or.inr ⟨t, ht, fun _ hx => hx⟩

theorem safe (h : LocalCover games a b) : Safe a b := by
    intro n
    induction n generalizing games a b with
    | zero => exact h.noWin
    | succ n ih =>
        refine ⟨h.noWin, Or.inr ?_⟩
        intro p hp
        refine ⟨h.noWinAfter hp, ?_⟩
        by_cases available : ∃ q, Free (Put a p) b q
        · obtain ⟨q, hq, _, cont⟩ := h.respond hp available
          exact Or.inr ⟨q, hq, ih cont⟩
        · exact Or.inl (fun q free => available ⟨q, free⟩)

end LocalCover
end Cube5

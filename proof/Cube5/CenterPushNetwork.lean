import Cube5.CenterPushCheck
import Cube5.NetworkMatch

namespace Cube5.Triangle
open Network

variable {x y o : Marks} {e : Links} {c : Claims}
variable {f : Cell → Cell}

def movedSlots (c : Claims) (f : Cell → Cell) : Claims :=
  fun p l => ∃ i, c i l ∧ f i = p

/-- Keep every reserve endpoint fixed and inject the ordinary slots into
    the new free cells. Each slot stays on all the lines it used to serve. -/
theorem Layout.remap (h : Layout x o e c) (apart : ∀ p, y p → ¬ o p)
    (reserved : ∀ {p q}, e p q → Free y o p)
    (used : ∀ {p l}, c p l → Free y o (f p))
    (avoid : ∀ {p l i j}, c p l → e i j → f p ≠ i)
    (inside : ∀ {p l}, c p l → f p ∈ l)
    (inj : ∀ {p l q m}, c p l → c q m → f p = f q → p = q) :
    Layout y o e (movedSlots c f) := by
  refine ⟨apart,h.flip,h.distinct,h.unique,reserved,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro _ _ ⟨_,a,rfl⟩
    exact h.line a
  · rintro _ _ ⟨_,a,rfl⟩
    exact inside a
  · rintro _ _ ⟨_,a,rfl⟩
    exact used a
  · rintro _ _ _ ⟨_,a,rfl⟩ g
    exact avoid a g rfl
  · rintro _ _ ⟨_,a,rfl⟩
    obtain ⟨j,diff,b⟩ := h.other a
    exact ⟨f j,fun eq => diff (inj b a eq),j,b,rfl⟩
  · intro p
    by_cases present : ∃ l, movedSlots c f p l
    · obtain ⟨_,i,a,rfl⟩ := present
      have old {m} (b : movedSlots c f (f i) m) : c i m := by
        obtain ⟨_,s,eq⟩ := b
        exact inj s a eq ▸ s
      rcases h.reuse i with one | ⟨u,v,pair,both⟩
      · exact .inl (fun _ _ s t => one _ _ (old s) (old t))
      exact .inr ⟨u,v,pair,fun _ s => both _ (old s)⟩
    exact .inl (fun l _ b _ => (present ⟨l,b⟩).elim)
  · intro l hl
    rcases h.cover _ hl with block | pair | ⟨p,z⟩
    · exact .inl block
    · exact .inr (.inl pair)
    exact .inr (.inr ⟨f p,p,z,rfl⟩)

variable {t : Table} {slots pool xs os : List Cell} {allowed : Links}

/-- These local conditions can be checked once per layout for every
    later deletion set. Private slots may move along their own line. -/
structure Flexible (t : Table) (x o : Marks) (slots pool : List Cell) (allowed : Links) : Prop where
  members : ∀ i ∈ pool, Free x o i ∧ t.mate i = i ∧ (t.left i ≠ i → i ∈ slots)
  privateSlot : ∀ i ∈ slots, i ∈ pool ∧ t.left i = t.right i
  move : ∀ l ∈ lines, ∀ i ∈ l, i ∈ slots → t.left i ∈ l → ∀ j, allowed i j → j ∈ l
  endpoints : ∀ i ∈ slots, ∀ j, allowed i j → j ∈ pool

theorem flexible_standing (ok : checked t xs os = true)
    (room : Flexible t (On xs) (On os) slots pool allowed)
    (denied : Marks) (inc : ∀ i, denied i → i ∈ pool)
    (matchable : ∃ f : Cell → Cell,
      (∀ i ∈ slots, f i ∈ pool ∧ allowed i (f i) ∧ ¬ denied (f i)) ∧
      ∀ i ∈ slots, ∀ j ∈ slots, f i = f j → i = j) :
    Threat.Standing (fun i => On xs i ∨ denied i) (On os) := by
  unfold checked at ok
  have test := of_decide_eq_true ok
  have h := of_table (t := t) (x := On xs) (o := On os) test.1 test.2
  obtain ⟨f,g,inj⟩ := matchable
  let k := fun i : Cell => if i ∈ slots then f i else i
  have fixed {p q} (a : reserves t (On xs) (On os) p q) : p ∉ pool :=
    fun m => a.1 (((room.members p m).2.1).symm.trans a.2.1)
  have out {p l} (a : claim t (On xs) (On os) p l) (m : p ∉ slots) : p ∉ pool :=
    fun u => m ((room.members p u).2.2 (Ne.symm a.2.2.1.2.2.1))
  apply Layout.standing (e := reserves t (On xs) (On os)) (c := movedSlots (claim t (On xs) (On os)) k)
  apply Layout.remap h
  · intro i hi
    exact hi.elim (h.apart i) (fun m => (room.members i (inc _ m)).1.2)
  · intro p q a
    exact ⟨fun m => m.elim (h.ready a).1 (fun d => fixed a (inc _ d)),(h.ready a).2⟩
  · intro p l a
    by_cases mem : p ∈ slots
    · have pf := (room.members _ (g _ mem).1).1
      rw [show k p = f p from if_pos mem]
      exact ⟨fun m => m.elim pf.1 (g _ mem).2.2,pf.2⟩
    rw [show k p = p from if_neg mem]
    exact ⟨fun m => m.elim (h.vacant a).1 (fun d => out a mem (inc _ d)),(h.vacant a).2⟩
  · intro p l i j a r eq
    by_cases mem : p ∈ slots
    · rw [show k p = f p from if_pos mem] at eq
      exact fixed r (eq ▸ (g p mem).1)
    rw [show k p = p from if_neg mem] at eq
    exact h.disjoint a (eq.symm ▸ r)
  · intro p l a
    by_cases mem : p ∈ slots
    · have hit : t.left p ∈ l := a.2.2.1.2.2.2.1.elim id
        (fun z => (room.privateSlot p mem).2.symm ▸ z)
      rw [show k p = f p from if_pos mem]
      exact room.move l a.1 p a.2.1 mem hit _ (g p mem).2.1
    rw [show k p = p from if_neg mem]
    exact a.2.1
  · intro p l q m a b eq
    by_cases ip : p ∈ slots <;> by_cases iq : q ∈ slots <;> simp only [k,ip,iq,if_true,if_false] at eq
    · exact inj _ ip _ iq eq
    · exact (out b iq (eq ▸ (g _ ip).1)).elim
    · exact (out a ip (eq.symm ▸ (g _ iq).1)).elim
    · exact eq

theorem flexible_safe (ok : checked t xs os = true)
    (room : Flexible t (On xs) (On os) slots pool allowed)
    (denied : Marks) (inc : ∀ i, denied i → i ∈ pool)
    (matchable : ∃ f : Cell → Cell,
      (∀ i ∈ slots, f i ∈ pool ∧ allowed i (f i) ∧ ¬ denied (f i)) ∧
      ∀ i ∈ slots, ∀ j ∈ slots, f i = f j → i = j) :
    Safe (fun i => On xs i ∨ denied i) (On os) :=
  (flexible_standing ok room denied inc matchable).safe

open Classical in
theorem network_standing {code : Word → Prop} {level : Cell → Nat}
    (ok : checked t xs os = true)
    (room : Flexible t (On xs) (On os) slots pool allowed)
    (linked : Linked code slots allowed level) (ns : slots.Nodup) (np : pool.Nodup)
    (denied : Marks) (inc : ∀ i, denied i → i ∈ pool)
    (free : FreeOn code (pool.filter fun i => decide (denied i))) :
    Threat.Standing (fun i => On xs i ∨ denied i) (On os) :=
  flexible_standing ok room denied inc (match_free linked ns np (fun _ hi =>
    (room.privateSlot _ hi).1) room.endpoints denied free)

open Classical in
theorem network_safe {code : Word → Prop} {level : Cell → Nat}
    (ok : checked t xs os = true)
    (room : Flexible t (On xs) (On os) slots pool allowed)
    (linked : Linked code slots allowed level) (ns : slots.Nodup) (np : pool.Nodup)
    (denied : Marks) (inc : ∀ i, denied i → i ∈ pool)
    (free : FreeOn code (pool.filter fun i => decide (denied i))) :
    Safe (fun i => On xs i ∨ denied i) (On os) :=
  flexible_safe ok room denied inc (match_free linked ns np (fun _ hi =>
    (room.privateSlot _ hi).1) room.endpoints denied free)

end Cube5.Triangle

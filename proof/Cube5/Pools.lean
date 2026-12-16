import Cube5.Index
import Cube5.Opening

namespace Cube5.Packed

def Bit (s : Nat) (p : Cell) := s.testBit p.val = true

/-- A partial cover, independent of any particular position. Its cells must
    still be available to O. Uncovered lines must already be blocked. -/
def Solid (s e : Nat) : Prop :=
  ∃ (ι : Type) (g : ι → Targets),
    (∀ i, Guarded (g i)) ∧
    (∀ i p, Uses (g i) p → Bit s p) ∧
    (∀ i j p, Uses (g i) p → Uses (g j) p → i = j) ∧
    ∀ l k, Indexed l k → e.testBit k = true → ∃ i, ∃ t ∈ g i, t ⊆ l

theorem Solid.empty : Solid 0 0 := by
  refine ⟨Empty, Empty.elim, (fun i => Empty.elim i), (fun i => Empty.elim i),
    (fun i => Empty.elim i), ?_⟩
  intro l k _ h
  simp at h

theorem separate {s t : Nat} (dis : s &&& t = 0) (p : Cell) :
    Bit s p → ¬ Bit t p := by
  intro hp hq
  have h : (s &&& t).testBit p.val = true := by rw [Nat.testBit_and, hp, hq]; rfl
  simp [dis] at h

theorem Solid.join {s e t d : Nat} (left : Solid s e) (right : Solid t d)
    (dis : s &&& t = 0) : Solid (s ||| t) (e ||| d) := by
  obtain ⟨ι, g, guards, held, uniq, hits⟩ := left
  obtain ⟨κ, f, guards', held', uniq', hits'⟩ := right
  refine ⟨Sum ι κ, Sum.elim g f, ?_, ?_, ?_, ?_⟩
  · rintro (i|i)
    · exact guards i
    · exact guards' i
  · rintro (i|i) p hp <;> rw [Bit, Nat.testBit_or, Bool.or_eq_true]
    · exact Or.inl (held i p hp)
    · exact Or.inr (held' i p hp)
  · rintro (i|i) (j|j) p hp hq
    · exact congrArg Sum.inl (uniq i j p hp hq)
    · exact False.elim (separate dis p (held i p hp) (held' j p hq))
    · exact False.elim (separate dis p (held j p hq) (held' i p hp))
    · exact congrArg Sum.inr (uniq' i j p hp hq)
  · intro l k idx h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hl | hr
    · obtain ⟨i, hi⟩ := hits _ _ idx hl
      exact ⟨.inl i, hi⟩
    · obtain ⟨i, hi⟩ := hits' _ _ idx hr
      exact ⟨.inr i, hi⟩

def blocked : List Cell → Nat
  | [] => 0
  | p :: ps => tag p ||| blocked ps

theorem blocked_hit {l xs : List Cell} {k : Nat} (idx : Indexed l k)
    (h : (blocked xs).testBit k = true) : ∃ p ∈ l, On xs p := by
  induction xs with
  | nil => simp [blocked] at h
  | cons p ps ih =>
    rw [blocked, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hp | rest
    · exact ⟨p, idx.2 p hp, List.mem_cons_self⟩
    obtain ⟨q, hq, live⟩ := ih rest
    exact ⟨q, hq, List.mem_cons_of_mem _ live⟩

theorem Solid.safe {xs ys : List Cell} {s e : Nat} (solid : Solid s e)
    (free : lineMask xs &&& (s ||| lineMask ys) = 0)
    (done : blocked ys ||| e = 2^109-1) : Safe (On xs) (On ys) := by
  obtain ⟨ι, g, guards, held, uniq, hits⟩ := solid
  have apart (p : Cell) (hp : On xs p) : ¬ (Bit s p ∨ On ys p) := by
    intro h
    apply separate free p ((lineMask_spec p xs).mpr hp)
    rw [Bit, Nat.testBit_or, Bool.or_eq_true, lineMask_spec]
    exact h
  have cover : LocalCover g (On xs) (On ys) := by
    refine ⟨fun p hp h => apart p hp (.inr h), guards,
      fun i p hu hp => apart p hp (.inl (held i p hu)), uniq, ?_⟩
    intro l hl
    obtain ⟨k, idx⟩ := indexed l hl
    have hit : (blocked ys ||| e).testBit k = true := by
      rw [done, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true idx.1
    rw [Nat.testBit_or, Bool.or_eq_true] at hit
    exact Or.imp (blocked_hit idx) (hits l k idx) hit
  exact cover.safe

/-- An entire line shares a bit with a list of cells exactly where all its
    cells' incidence tables agree. Only the forward direction is required. -/
def shared : List Cell → Nat
  | [] => 2^109-1
  | p :: ps => tag p &&& shared ps

def matched : Targets → Nat
  | [] => 0
  | t :: ts => shared t ||| matched ts

theorem match_hit {ts : Targets} {l : List Cell} {k : Nat} (idx : Indexed l k)
    (hit : (matched ts).testBit k = true) : ∃ t ∈ ts, t ⊆ l := by
  induction ts with
  | nil => simp [matched] at hit
  | cons t ts ih =>
    rw [matched, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with ht | more
    · refine ⟨t, List.mem_cons_self, ?_⟩
      clear ih
      induction t with
      | nil => simp
      | cons p ps rest =>
        rw [shared, Nat.testBit_and, Bool.and_eq_true] at ht
        intro q hq
        rcases List.mem_cons.mp hq with rfl | tail
        · exact idx.2 q ht.1
        · exact rest ht.2 tail
    obtain ⟨w, hw, good⟩ := ih more
    exact ⟨w, List.mem_cons_of_mem _ hw, good⟩

theorem single {ts : Targets} {s : Nat} (guard : Guarded ts)
    (support : ∀ p, Uses ts p → Bit s p) : Solid s (matched ts) :=
  ⟨Unit, fun _ => ts, fun _ => guard, fun _ => support, fun _ _ _ _ _ => rfl,
    fun _ _ idx h => ⟨(), match_hit idx h⟩⟩

end Cube5.Packed

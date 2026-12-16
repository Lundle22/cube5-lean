import Cube5.NetworkPlan

namespace Cube5.NetStamp
open Packed Network

def byte (w : Nat) (p : Cell) := (w >>> (7*p.val)) &&& 127

def goodTarget (s f r : Nat) (t : List Cell) : Bool :=
  t.all fun p => s.testBit p.val && byte f p == 127 &&
    (byte r p == 0 || shared t == 2^(byte r p - 1))

structure Stamp where
  word : Nat
  cells : Nat
  edge : Nat
  footprint : Nat
  useAt : Nat
  valid : unique (Packed.slots catalog word) = true ∧
    lineMask (Packed.slots catalog word) = cells ∧
    matched (placed catalog word) = edge ∧
    (placed catalog word).all (goodTarget cells footprint useAt) = true

def Guard (g : Wiring) (r : Nat) (p : Cell) : Prop :=
  ∀ k, (tag p).testBit k = true → (byte r p = 0 ∨ k = byte r p - 1) →
    (tag (g.first p)).testBit k = true ∧ (tag (g.second p)).testBit k = true

def quick (g : Wiring) (m r : Nat) (p : Cell) : Bool :=
  let a := g.first p
  let b := g.second p
  if p == a then b == p && g.bits p == 0
  else
    m.testBit a.val && m.testBit b.val &&
    decide (g.level a < g.level p) && decide (g.level b < g.level p) &&
    (g.bits p == if a = b then g.bits a else g.bits a ^^^ g.bits b) &&
    !(byte r p == 0) && (tag a).testBit (byte r p - 1) && (tag b).testBit (byte r p - 1)

def walk (g : Wiring) (s m r : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (!s.testBit n || quick g m r ⟨n%125,Nat.mod_lt _ (by decide)⟩) && walk g s m r n

variable {g : Wiring} {s e m r f : Nat} {p : Cell}
theorem walk_at {n : Nat} (check : walk g s m r n = true) (lt : p.val < n)
    (here : Bit s p) : quick g m r p = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [walk,Bool.and_eq_true,Bool.or_eq_true] at check
    by_cases eq : p.val = n
    · subst n
      have same : (⟨p.val%125,Nat.mod_lt _ (by decide)⟩ : Cell) = p :=
        Fin.ext (Nat.mod_eq_of_lt p.isLt)
      rw [same] at check
      exact check.1.resolve_left (by simp [show s.testBit p.val = true from here])
    exact ih check.2 (by omega)

theorem quick_ok {xs : List Cell} (check : quick g (lineMask xs) r p = true) :
    rule g xs p = true ∧ Guard g r p := by
  unfold quick at check
  unfold rule
  dsimp only at check ⊢
  split at check
  · rename_i eq
    rw [if_pos eq]
    refine ⟨check,?_⟩
    have a := eq_of_beq eq
    have b := eq_of_beq (Bool.and_eq_true_iff.mp check).1
    intro k t _
    rwa [← a,b,and_self]
  · rename_i ne
    rw [if_neg ne]
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at check
    refine ⟨check.1.1.1,?_⟩
    intro k _ h
    have nz : byte r p ≠ 0 := by
      intro eq
      have half := check.1.1.2
      simp [eq] at half
    rw [h.resolve_left nz]
    exact ⟨check.1.2,check.2⟩

theorem byte_mask (mask : f &&& r = e) (full : byte f p = 127) : byte r p = byte e p := by
  unfold byte at *
  rw [← mask]
  apply Nat.eq_of_testBit_eq
  intro k
  have eq := congrArg (fun n : Nat => n.testBit k) full
  simp only [Nat.testBit_and,Nat.testBit_shiftRight] at eq ⊢
  by_cases h : Nat.testBit 127 k = true
  · rw [h,Bool.and_true] at eq
    rw [eq,Bool.true_and]
  · simp [Bool.eq_false_iff.mpr h]

theorem shared_at {t : List Cell} {k : Nat} :
    (shared t).testBit k = true ↔ k < 109 ∧ ∀ p ∈ t, (tag p).testBit k = true := by
  induction t with
  | nil => rw [shared,Nat.testBit_two_pow_sub_one]; simp
  | cons a xs ih =>
    simp only [shared,Nat.testBit_and,Bool.and_eq_true,ih,List.forall_mem_cons]
    exact and_left_comm

theorem expand_shared {t : List Cell} {u : Nat} (mask : f &&& r = u)
    (check : goodTarget s f u t = true)
    (allow : ∀ p, Bit s p → Guard g r p) :
    shared (t ++ (t.map g.first ++ t.map g.second)) = shared t := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [shared_at,shared_at]
  constructor
  · exact fun h => ⟨h.1,fun p hp => h.2 p (List.mem_append_left _ hp)⟩
  rintro ⟨low,h⟩
  have ok (p : Cell) (hp : p ∈ t) :
      (tag (g.first p)).testBit k = true ∧ (tag (g.second p)).testBit k = true := by
    have atP := List.all_eq_true.mp check p hp
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at atP
    apply allow p atP.1.1 k (h p hp)
    rw [byte_mask mask atP.1.2]
    refine atP.2.imp_right ?_
    intro eq
    have pos := shared_at.mpr (show k < 109 ∧ ∀ p ∈ t, (tag p).testBit k = true from ⟨low,h⟩)
    rw [eq,Nat.testBit_two_pow,decide_eq_true_eq] at pos
    exact pos.symm
  refine ⟨low,?_⟩
  intro p hp
  rcases List.mem_append.mp hp with mem | more
  · exact h p mem
  rcases List.mem_append.mp more with left | right
  · obtain ⟨i,m,rfl⟩ := List.mem_map.mp left
    exact (ok i m).1
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp right
  exact (ok i m).2

theorem expand_list {ts : Targets} {u : Nat} (mask : f &&& r = u)
    (check : ts.all (goodTarget s f u) = true)
    (allow : ∀ p, Bit s p → Guard g r p) :
    matched (ts.map fun t => t ++ (t.map g.first ++ t.map g.second)) = matched ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at check
    rw [List.map_cons,matched,matched,expand_shared mask check.1 allow,ih check.2]

end Cube5.NetStamp

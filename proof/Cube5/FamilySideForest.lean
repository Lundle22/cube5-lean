import Cube5.TileStamp

namespace Cube5.FamilySide
open Packed

/-- Only one attacked cell needs to be avoided in each pool. -/
def Sparse (a : Marks) (ps : List Cell) : Prop :=
  ∃ x ∈ ps, ∀ p ∈ ps, a p → p = x

/-- A solid cover is allowed to choose a smaller support to avoid the attacker. -/
def Adapt (a : Marks) (s e : Nat) : Prop :=
  ∃ u, Solid u e ∧ (∀ i : Nat, u.testBit i = true → s.testBit i = true) ∧
    ∀ p : Cell, Bit u p → ¬ a p

variable {a : Marks} {s t e d : Nat}

theorem Adapt.fixed (proof : Solid s e) (clear : ∀ p, Bit s p → ¬ a p) : Adapt a s e :=
  ⟨s,proof,fun _ h => h,clear⟩

theorem Adapt.join (left : Adapt a s e) (right : Adapt a t d) (dis : s &&& t = 0) :
    Adapt a (s ||| t) (e ||| d) := by
  obtain ⟨u,lu,us,free⟩ := left
  obtain ⟨v,rv,vt,free'⟩ := right
  have sep : u &&& v = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : (u &&& v).testBit i = true
    · rw [Nat.testBit_and, Bool.and_eq_true] at h
      have bad : (s &&& t).testBit i = true := by
        rw [Nat.testBit_and, Bool.and_eq_true]
        exact ⟨us i h.1,vt i h.2⟩
      simp [dis] at bad
    · rw [Nat.zero_testBit]
      exact Bool.eq_false_iff.mpr h
  refine ⟨u ||| v, lu.join rv sep, ?_,?_⟩
  · intro i hi
    simp only [Nat.testBit_or, Bool.or_eq_true] at hi ⊢
    exact hi.imp (us i) (vt i)
  · intro p hp
    rw [Bit, Nat.testBit_or, Bool.or_eq_true] at hp
    exact hp.elim (free p) (free' p)

theorem Adapt.pool {ps : List Cell} (sparse : Sparse a ps) (nd : ps.Nodup)
    (assign : ∀ p ∈ ps, Solid (lineMask (ps.erase p)) e ∧
      lineMask (ps.erase p) &&& lineMask ps = lineMask (ps.erase p)) :
    Adapt a (lineMask ps) e := by
  obtain ⟨x,mem,only⟩ := sparse
  obtain ⟨proof,sub⟩ := assign _ mem
  refine ⟨_,proof,?_,?_⟩
  · intro i hi
    have hit := hi
    rw [← sub,Nat.testBit_and,Bool.and_eq_true] at hit
    exact hit.2
  · intro p hp owned
    obtain ⟨ne, inside⟩ := nd.mem_erase_iff.mp ((lineMask_spec p _).mp hp)
    exact ne (only p inside owned)

theorem Adapt.safe {ys : List Cell} (cover : Adapt a s e)
    (apart : ∀ p, a p → ¬ On ys p) (all : blocked ys ||| e = 2^109 - 1) :
    Safe a (On ys) := by
  obtain ⟨u,⟨ι,g,guards,held,unique,hits⟩,_,clear⟩ := cover
  have ok : LocalCover g a (On ys) := by
    refine ⟨apart,guards,fun i p hp => clear p (held i p hp),unique,?_⟩
    intro l hl
    obtain ⟨k,idx⟩ := indexed l hl
    have hit : (blocked ys ||| e).testBit k = true := by
      rw [all,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true idx.1
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    exact hit.imp (blocked_hit idx) (hits l k idx)
  exact ok.safe

def fits (s e : Nat) : List TileStamp → Nat → Nat → Bool
  | [], u, k => u == s && k == e
  | z :: zs, u, k => (u &&& z.support == 0) &&
      fits s e zs (u ||| z.support) (k ||| z.covered)

theorem extend {u k : Nat} {zs : List TileStamp}
    (prior : Solid u k) (pass : fits s e zs u k = true) : Solid s e := by
  induction zs generalizing u k with
  | nil =>
    simp only [fits,Bool.and_eq_true,beq_iff_eq] at pass
    rw [← pass.1,← pass.2]
    exact prior
  | cons z zs ih =>
    simp only [fits,Bool.and_eq_true,beq_iff_eq] at pass
    exact ih (prior.join z.proof pass.1) pass.2

theorem tileList (zs : List TileStamp) (pass : fits s e zs 0 0 = true) : Solid s e :=
  extend Solid.empty pass

end Cube5.FamilySide

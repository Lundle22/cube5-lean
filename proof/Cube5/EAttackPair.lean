import Cube5.EAttackFour
import Cube5.GridBits
import Cube5.FamilySideSix

namespace Cube5.EAttack
open Packed FamilyLate

def together : List (List Cell) → Nat
  | [] => 0
  | b :: rest => raster (lineMask b) b ||| together rest

def cross (bags : List (List Cell)) : Nat :=
  let a := raster (lineMask bags.flatten) bags.flatten
  a ^^^ (a &&& together bags)

theorem samePool {p q : Cell} {bags : List (List Cell)} :
    (together bags).testBit (128*p.val+q.val) = true ↔ ∃ b ∈ bags, p ∈ b ∧ q ∈ b := by
  induction bags with
  | nil => simp [together]
  | cons b bs ih =>
    rw [together,Nat.testBit_or,Bool.or_eq_true,raster_spec,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨d,m,h⟩)
      · exact ⟨b,.inl rfl,h⟩
      exact ⟨d,.inr m,h⟩
    · rintro ⟨d,(rfl|m),h⟩
      · exact .inl h
      exact .inr ⟨d,m,h⟩

theorem crossing {p q : Cell} {bags : List (List Cell)} :
    (cross bags).testBit (128*p.val+q.val) = true ↔
    (p ∈ bags.flatten ∧ q ∈ bags.flatten) ∧ ¬ ∃ b ∈ bags, p ∈ b ∧ q ∈ b := by
  rw [← raster_spec,← samePool,cross,Nat.testBit_xor,Nat.testBit_and]
  generalize (raster (lineMask bags.flatten) bags.flatten).testBit (128*p.val+q.val) = a
  generalize (together bags).testBit (128*p.val+q.val) = b
  cases a <;> cases b <;> decide

def Duo (xs ys : List Cell) (m : Nat) : Prop :=
  ∀ p q : Cell, m.testBit (128*p.val+q.val) = true →
    ∃ z, z ∉ q :: p :: xs ∧ z ∉ ys ∧ Safe (On (q :: p :: xs)) (On (z :: ys))

theorem combineDuo {xs ys : List Cell} {m n : Nat} (l : Duo xs ys m) (r : Duo xs ys n) :
    Duo xs ys (m ||| n) := by
  intro p q h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (l p q) (r p q)

theorem pairSpread {xs ys : List Cell} {r : Cell} {bags : List (List Cell)}
    (plan : Triple xs ys ([r] :: bags)) (fresh : r ∉ bags.flatten) :
    Duo (r :: xs) ys (cross bags) := by
  intro p q h
  obtain ⟨⟨hp,hq⟩,sep⟩ := crossing.mp h
  have rp : p ≠ r := fun e => fresh (e ▸ hp)
  have rq : q ≠ r := fun e => fresh (e ▸ hq)
  apply plan r p q
  refine ⟨by simp,by simp [hp],by simp [hq],?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · simp [rp,rq]
  exact ⟨fun m => False.elim (fresh (List.mem_flatten.mpr ⟨t,ht,m⟩)),
    fun mp mq => sep ⟨t,ht,mp,mq⟩⟩

def separatePairs (pool : List Cell) := cross (pool.map fun p => [p])

theorem firstDuo {xs ys : List Cell} {m : Nat} (z : Cell) (pool : List Cell)
    (plan : Duo xs (z :: ys) m)
    (free : z ∉ xs ∧ z ∉ ys ∧ z ∉ pool)
    (full : lineMask xs ||| lineMask (z :: ys) ||| lineMask pool = 2^125-1)
    (present : (1 : Cell) ∈ pool ∧ (2 : Cell) ∈ pool)
    (done : separatePairs pool &&& m = separatePairs pool) :
    Branches xs ys (lineMask pool) := by
  intro p hp
  have mem := (lineMask_spec p pool).mp hp
  have ans (q : Cell) (mq : q ∈ pool) (ne : q ≠ p) :
      ∃ v, v ∉ q :: p :: xs ∧ v ∉ z :: ys ∧ Safe (On (q :: p :: xs)) (On (v :: z :: ys)) := by
    apply plan p q
    have here : (separatePairs pool).testBit (128*p.val+q.val) = true := by
      apply crossing.mpr
      refine ⟨⟨List.mem_flatten.mpr ⟨[p], List.mem_map.mpr ⟨p,mem,rfl⟩, by simp⟩,
        List.mem_flatten.mpr ⟨[q], List.mem_map.mpr ⟨q,mq,rfl⟩, by simp⟩⟩, ?_⟩
      rintro ⟨t,ht,pt,qt⟩
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp ht
      exact ne ((List.mem_singleton.mp qt).trans (List.mem_singleton.mp pt).symm)
    have ok := congrArg (fun v : Nat => v.testBit (128*p.val+q.val)) done
    simp only [Nat.testBit_and,here,Bool.true_and] at ok
    exact ok
  refine ⟨z,fun h => (List.mem_cons.mp h).elim (fun e => free.2.2 (e ▸ mem)) free.1,free.2.1,?_⟩
  have clear : ¬ Win (On (p :: xs)) := by
    obtain ⟨q,mq,ne⟩ : ∃ q ∈ pool, q ≠ p := by
      by_cases e : p = 1
      · exact ⟨2,present.2,by rw [e]; decide⟩
      exact ⟨1,present.1,Ne.symm e⟩
    obtain ⟨v,_,_,safe⟩ := ans q mq ne
    exact fun w => safe.noWin (win_mono (fun _ h => List.mem_cons_of_mem q h) w)
  apply Safe.of_step clear
  right
  intro q legal
  have bit : (lineMask xs ||| lineMask (z :: ys) ||| lineMask pool).testBit q.val = true := by
    rw [full,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true q.isLt
  simp only [Nat.testBit_or,Bool.or_eq_true,lineMask_spec] at bit
  have mq := bit.resolve_left (fun h => h.elim (fun h' => legal.1 (List.mem_cons_of_mem p h')) legal.2)
  obtain ⟨v,va,vb,safe⟩ := ans q mq (fun e => legal.1 (List.mem_cons.mpr (.inl e)))
  rw [put_on]
  exact ⟨safe.noWin,.inr ⟨v,⟨va,vb⟩,by rw [put_on];exact safe⟩⟩

structure PairBranch (xs ys : List Cell) where
  table : Nat
  proof : Duo xs ys table

def packDuo {xs ys : List Cell} {m : Nat} (h : Duo xs ys m) : PairBranch xs ys := ⟨m,h⟩

def joinDuo {xs ys : List Cell} (l r : PairBranch xs ys) : PairBranch xs ys :=
  packDuo (combineDuo l.proof r.proof)

theorem specialDuo {xs ys : List Cell} (a b z : Cell)
    (fresh : z ∉ a :: b :: xs ∧ z ∉ ys)
    (plan : Safe (On (a :: b :: xs)) (On (z :: ys))) :
    Duo xs ys (raster (lineMask [a]) [b] ||| raster (lineMask [b]) [a]) := by
  intro p q h
  rw [Nat.testBit_or,Bool.or_eq_true,raster_spec,raster_spec] at h
  simp only [List.mem_singleton] at h
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨z,fresh.1,fresh.2,plan⟩
  · have eq : On (q :: p :: xs) = On (p :: q :: xs) := by
      funext i
      apply propext
      exact (List.Perm.swap p q xs).mem_iff
    refine ⟨z,?_,fresh.2,by rwa [eq]⟩
    exact fun m => fresh.1 ((List.Perm.swap p q xs).mem_iff.mp m)

end Cube5.EAttack

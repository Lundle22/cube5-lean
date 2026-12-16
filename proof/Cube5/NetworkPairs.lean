import Cube5.NetworkPlan
import Cube5.QuadMask

namespace Cube5.Network.Pairs
open Packed Delay QuadMask

def cut (s m : Nat) (b : Bool) :=
  if b then s &&& m else s ^^^ (s &&& m)

theorem cut_ok {s m i : Nat} {b : Bool} (hit : (cut s m b).testBit i = true) :
    s.testBit i = true ∧ m.testBit i = b := by
  cases b with
  | true => simpa only [cut,if_true,Nat.testBit_and,Bool.and_eq_true] using hit
  | false =>
    change (s ^^^ (s &&& m)).testBit i = true at hit
    rw [Nat.testBit_xor,Nat.testBit_and] at hit
    revert hit
    cases s.testBit i <;> cases m.testBit i <;> decide

def split : List Nat → Nat → Bool
  | [],s => s != 0
  | m :: ms,s => split ms (cut s m true) && split ms (cut s m false)

theorem split_ok {g : Wiring} {xs : List Cell} {s : Nat}
    (ok : split (xs.map g.bits) s = true) (wanted : Word) :
    ∃ i, s.testBit i = true ∧ ∀ p ∈ xs, (g.bits p).testBit i = wanted p := by
  induction xs generalizing s with
  | nil =>
    have nonempty : s ≠ 0 := by simpa [split] using ok
    obtain ⟨i,hi⟩ : ∃ i, s.testBit i = true := by
      apply Classical.byContradiction
      intro no
      apply nonempty
      apply Nat.eq_of_testBit_eq
      intro j
      have miss : s.testBit j ≠ true := fun e => no ⟨j,e⟩
      simp [Bool.eq_false_iff.mpr miss]
    exact ⟨i,hi,by simp⟩
  | cons x xs ih =>
    rw [List.map_cons,split,Bool.and_eq_true] at ok
    have branch : split (xs.map g.bits) (cut s (g.bits x) (wanted x)) = true := by
      cases wanted x
      · exact ok.2
      · exact ok.1
    obtain ⟨i,hit,rest⟩ := ih branch
    obtain ⟨h,e⟩ := cut_ok hit
    refine ⟨i,h,?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl | t
    · exact e
    exact rest j t

abbrev Bag := Nat × List Cell
def space (p : Plan) := p.ws.flatMap (Packed.slots catalog) ++ p.roots

def sound (p : Plan) (bs : List Bag) (x y : Cell) : Bool :=
  let used := lineMask (space p)
  used.testBit x.val && used.testBit y.val &&
    bs.all fun t => t.2.all fun z => used.testBit z.val && (p.g.bits z == t.1)

def allowed (a b c m : Nat) : List Bag → Nat
  | [] => 0
  | t :: ts =>
    (if split [a,b,c,t.1] m then lineMask t.2 else 0) ||| allowed a b c m ts

private theorem fits {a b c m : Nat} {bs : List Bag} {u : Cell}
    (hit : (allowed a b c m bs).testBit u.val = true) :
    ∃ t ∈ bs, u ∈ t.2 ∧ split [a,b,c,t.1] m = true := by
  induction bs with
  | nil => simp [allowed] at hit
  | cons t ts ih =>
    rw [allowed,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h|h
    · split at h
      · exact ⟨t,List.mem_cons_self,(lineMask_spec _ _).mp h,by assumption⟩
      simp at h
    obtain ⟨v,mem,good⟩ := ih h
    exact ⟨v,List.mem_cons_of_mem _ mem,good⟩

def matrix (a b m : Nat) (bs : List Bag) : List Bag → Nat
  | [] => 0
  | t :: ts => raster (allowed a b t.1 m bs) t.2 ||| matrix a b m bs ts

private theorem raster_sub {a b c m : Nat} {bs : List Bag} {xs : List Cell} {r u : Cell}
    (hit : (raster (allowed a b c m bs) xs).testBit (atPair r u) = true) :
    r ∈ xs ∧ ∃ t ∈ bs, u ∈ t.2 ∧ split [a,b,c,t.1] m = true := by
  have existsList : ∃ ys, allowed a b c m bs = lineMask ys := by
    clear hit
    induction bs with
    | nil => exact ⟨[],rfl⟩
    | cons t ts ih =>
      obtain ⟨ys,eq⟩ := ih
      rw [allowed,eq]
      split
      · refine ⟨t.2 ++ ys,?_⟩
        have append (us vs : List Cell) : lineMask us ||| lineMask vs = lineMask (us ++ vs) := by
          induction us with
          | nil => simp [lineMask]
          | cons z us rec => simp only [List.cons_append,lineMask,← rec,Nat.or_assoc]
        apply append
      exact ⟨ys,by simp⟩
  obtain ⟨ys,eq⟩ := existsList
  rw [eq,raster_spec] at hit
  exact ⟨hit.1,fits (by rw [eq,lineMask_spec]; exact hit.2)⟩

private theorem matrix_sound {a b m : Nat} {bs vs : List Bag} {r u : Cell}
    (hit : (matrix a b m bs vs).testBit (atPair r u) = true) :
    ∃ t ∈ vs, r ∈ t.2 ∧ ∃ v ∈ bs, u ∈ v.2 ∧ split [a,b,t.1,v.1] m = true := by
  induction vs with
  | nil => simp [matrix] at hit
  | cons t ts ih =>
    rw [matrix,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h|h
    · exact ⟨t,List.mem_cons_self,raster_sub h⟩
    obtain ⟨v,mem,good⟩ := ih h
    exact ⟨v,List.mem_cons_of_mem _ mem,good⟩

def test (p : Plan) (x y : Cell) (bs : List Bag) (m : Nat) :=
  matrix (p.g.bits x) (p.g.bits y) m bs bs

def Answered (x y : Cell) (mask : Nat) := ∀ r u : Cell, mask.testBit (atPair r u) = true →
  Answer (On [u,r,y,x,31,62,104]) (On [112,41,24,91,33,0])

theorem certify {p : Plan} (valid : Sound p) (x y : Cell) (bs : List Bag) (m : Nat)
    (accept : sound p bs x y = true) : Answered x y (test p x y bs m) := by
  intro r u hit
  obtain ⟨s,hs,rs,t,ht,ut,ok⟩ := matrix_sound hit
  simp only [sound,Bool.and_eq_true,List.all_eq_true,lineMask_spec,beq_iff_eq] at accept
  obtain ⟨hr,er⟩ := accept.2 s hs r rs
  obtain ⟨hu,eu⟩ := accept.2 t ht u ut
  have yes : split ([x,y,r,u].map p.g.bits) m = true := by
    simp only [List.map_cons,List.map_nil,er,eu]
    exact ok
  have independent : Independent p.g [u,r,y,x] := by
    intro w
    obtain ⟨i,_,h⟩ := split_ok yes w
    refine ⟨i,fun j hj => h _ ?_⟩
    simpa [or_comm,or_left_comm,or_assoc] using hj
  refine valid [u,r,y,x] ?_ independent
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact hu
  · exact hr
  · exact accept.1.2
  exact accept.1.1

end Cube5.Network.Pairs

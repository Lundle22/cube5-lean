import Cube5.TriGrid
import Cube5.PairBook
import Cube5.FamilyLate
namespace Cube5.TriGrid
open Packed FamilyLate
variable {xs ys as bs : List Cell} {m n : Nat}

/-- X6, X7 and X8 are chosen in this order. The two intervening O
    responses are already included in ys here. -/
def Book (xs ys : List Cell) (m : Nat) : Prop :=
  ∀ p q r : Cell, m.testBit (index p q r) = true →
    ∃ z, z ∉ r :: q :: p :: xs ∧ z ∉ ys ∧ Safe (On (r :: q :: p :: xs)) (On (z :: ys))

theorem leaf {bags : List (List Cell)} (t : Triple xs ys bags) :
    Book xs ys (mask bags) :=
  fun p q r h => t p q r (hit h)

theorem join (l : Book xs ys m) (u : Book xs ys n) :
    Book xs ys (m ||| n) := by
  intro p q r bit
  rw [Nat.testBit_or, Bool.or_eq_true] at bit
  exact bit.elim (l p q r) (u p q r)

theorem computed (source : Book xs ys m) (h : m = n) : Book xs ys n := h ▸ source

private theorem step {as bs : List Cell} (room : as.length + bs.length < 125)
    (next : ∀ p, Free (On as) (On bs) p →
      ∃ q, q ∉ p :: as ∧ q ∉ bs ∧ Safe (On (p :: as)) (On (q :: bs))) :
    Safe (On as) (On bs) := by
  have some : ∃ p, Free (On as) (On bs) p := by
    apply Classical.byContradiction
    intro no
    have total := cover_length (l := List.finRange 125) (xs := as ++ bs)
      (by decide +kernel) (by
        intro p _
        by_cases marked : p ∈ as
        · exact List.mem_append.mpr (.inl marked)
        exact List.mem_append.mpr (.inr (Classical.byContradiction
          (fun bad => no ⟨p,marked,bad⟩))))
    simp at total
    omega
  obtain ⟨p,h⟩ := some
  obtain ⟨_,_,_,future⟩ := next p h
  apply Safe.of_step (a := On as) (b := On bs) (fun w => future.noWin (win_mono (fun i hi => List.mem_cons_of_mem p hi) w))
  right
  intro x hx
  obtain ⟨q,fx,fy,after⟩ := next x hx
  rw [put_on]
  exact ⟨after.noWin,.inr ⟨q,⟨fx,fy⟩,by rw [put_on];exact after⟩⟩

def Middle (xs ys : List Cell) (m : Nat) : Prop :=
  ∀ p q : Cell, q ≠ p → m.testBit (128*p.val + q.val) = true →
    ∃ v, v ∉ q :: p :: xs ∧ v ∉ ys ∧ Safe (On (q :: p :: xs)) (On (v :: ys))

theorem union (l : Middle xs ys m) (u : Middle xs ys n) : Middle xs ys (m ||| n) := by
  intro p q ne bit
  rw [Nat.testBit_or,Bool.or_eq_true] at bit
  exact bit.elim (l p q ne) (u p q ne)

def box (ps qs rs : List Cell) : Nat :=
  let m := A ps &&& B qs &&& C rs
  m ^^^ (m &&& collisions singles)

theorem group (v : Cell) (ps qs rs : List Cell) (book : Book xs (v :: ys) m)
    (legal : v ∉ ps ++ qs ++ xs ++ ys)
    (room : xs.length + ys.length + 3 < 125)
    (all : lineMask rs ||| lineMask xs ||| lineMask (v :: ys) = 2^125 - 1)
    (covered : box ps qs rs &&& m = box ps qs rs) :
    Middle xs ys (raster (lineMask qs) ps) := by
  intro p q pq bit
  obtain ⟨hp,hq⟩ := (raster_spec ps qs p q).mp bit
  simp only [List.mem_append,not_or] at legal
  refine ⟨v,?_,legal.2,?_⟩
  · simp only [List.mem_cons,not_or]
    exact ⟨fun eq => legal.1.1.2 (eq ▸ hq),fun eq => legal.1.1.1 (eq ▸ hp),legal.1.2⟩
  apply step (by simp; omega)
  intro r fr
  have pr : r ≠ p := fun e => fr.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl e))))
  have qr : r ≠ q := fun e => fr.1 (List.mem_cons.mpr (.inl e))
  have inR : (lineMask rs ||| lineMask xs ||| lineMask (v :: ys)).testBit r.val = true := by
    rw [all,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true r.isLt
  simp only [Nat.testBit_or,Bool.or_eq_true,lineMask_spec] at inR
  have hr := (inR.resolve_right fr.2).resolve_right
    (fun h => fr.1 (List.mem_cons_of_mem q (List.mem_cons_of_mem p h)))
  have inside : (box ps qs rs).testBit (index p q r) = true := by
    simp only [box,Nat.testBit_xor,Nat.testBit_and,distinct pq pr qr,Bool.and_false,
      Bool.xor_false,Bool.and_eq_true,aspec,bspec,cspec]
    exact ⟨⟨hp,hq⟩,hr⟩
  rw [← covered,Nat.testBit_and,Bool.and_eq_true] at inside
  exact book p q r inside.2

def diag : List Cell → Nat
  | [] => 0
  | p :: xs => 2^(128*p.val+p.val) ||| diag xs
def collisions2 := diag (List.finRange 125)
theorem different {p q : Cell} (ne : q ≠ p) :
    collisions2.testBit (128*p.val+q.val) ≠ true := by
  unfold collisions2
  generalize List.finRange 125 = ps
  induction ps with
  | nil => simp [diag]
  | cons a ps ih =>
    rw [ne_eq,diag,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,not_or]
    refine ⟨?_,ih⟩
    intro eq
    have ap : a.val = p.val := by omega
    exact ne (Fin.ext (by omega))

theorem start (u : Cell) (ps qs : List Cell) (middle : Middle xs (u :: ys) m)
    (legal : u ∉ ps ++ xs ++ ys)
    (room : xs.length + ys.length + 2 < 125)
    (all : lineMask qs ||| lineMask xs ||| lineMask (u :: ys) = 2^125 - 1)
    (covered : raster (lineMask qs) ps &&& (m ||| collisions2) = raster (lineMask qs) ps) :
    Branches xs ys (lineMask ps) := by
  intro p hp
  have ip := (lineMask_spec p ps).mp hp
  simp only [List.mem_append,not_or] at legal
  refine ⟨u, fun h => (List.mem_cons.mp h).elim (fun eq => legal.1.1 (eq ▸ ip)) legal.1.2,
    legal.2,?_⟩
  apply step (by simp; omega)
  intro q fq
  have ne : q ≠ p := fun e => fq.1 (List.mem_cons.mpr (.inl e))
  have inQ : (lineMask qs ||| lineMask xs ||| lineMask (u :: ys)).testBit q.val = true := by
    rw [all,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true q.isLt
  simp only [Nat.testBit_or,Bool.or_eq_true,lineMask_spec] at inQ
  have iq := (inQ.resolve_right fq.2).resolve_right
    (fun h => fq.1 (List.mem_cons_of_mem p h))
  have bit := (raster_spec ps qs p q).mpr ⟨ip,iq⟩
  rw [← covered,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true] at bit
  exact middle p q ne (bit.2.resolve_right (different ne))

end Cube5.TriGrid

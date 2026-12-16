import Cube5.NetStampSweep
import Cube5.NetStampProjectMove

namespace Cube5.QuietPlans
open NetStamp NetStamp.Rows NetStamp.Triple Network QuadMask Delay Book
set_option maxHeartbeats 1500000

abbrev guards : List Cell := [0,24,33,91,104]
abbrev SafePair (a b c : Cell) (n : Nat) := Double.Report [a,b,c,62] guards n

structure Device where
  board : Board
  sound : Project.Report [62] guards board
  valid : board.all (fastChecked (2^125-1)) = true

def power (a b c : Cell) : List Device → Nat
  | [] => 0
  | d :: ds => Nat.lor (Sweep.matrix a b c d.board) (power a b c ds)

theorem generate (a b c : Cell) (ds : List Device) : SafePair a b c (power a b c ds) := by
  induction ds with
  | nil => exact Triple.empty
  | cons d ds ih => exact Double.combine (Sweep.verified d.sound d.valid a b c) ih

def takeBack (f : Plane → Nat) (k n : Nat) : List Strip → Nat
  | [] => 0
  | z :: zs =>
    Nat.lor (Nat.land (f z.plane)
      (Nat.shiftRight (Nat.shiftLeft n (Nat.mul k z.drop)) (Nat.mul k z.lift))) (takeBack f k n zs)

def pull (ss : List Strip) (n : Nat) :=
  takeBack Plane.down 1 (takeBack Plane.across 128 n ss) ss

def Accurate (f : Cell → Cell) (ss : List Strip) : Prop :=
  ∀ z ∈ ss, checked (2^125-1) z.plane = true ∧
    ∀ i : Cell, bitRow z.plane i = true → i.val + z.lift = (f i).val + z.drop

instance (f : Cell → Cell) (ss : List Strip) : Decidable (Accurate f ss) := by
  unfold Accurate; infer_instance

variable {f : Cell → Cell} {ss : List Strip} {n m k : Nat} {a b c : Cell}

private theorem fromStrip {h : Plane → Nat} {i j : Nat}
    (hit : (takeBack h k n ss).testBit i = true)
    (matchAt : ∀ z ∈ ss, (h z.plane).testBit i = true → i + k*z.lift = j + k*z.drop) :
    n.testBit j = true := by
  induction ss with
  | nil => simp [takeBack] at hit
  | cons z zs ih =>
    change ((h z.plane &&& ((n <<< (k*z.drop)) >>> (k*z.lift))) |||
      takeBack h k n zs).testBit i = true at hit
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with hit|hit
    · rw [Nat.testBit_and,Bool.and_eq_true] at hit
      have eq := matchAt z List.mem_cons_self hit.1
      have row := hit.2
      rw [Nat.testBit_shiftRight,Nat.add_comm,eq,Nat.testBit_shiftLeft,Nat.add_sub_cancel,
        Bool.and_eq_true] at row
      exact row.2
    exact ih hit (fun z hz => matchAt z (List.mem_cons_of_mem _ hz))

theorem pulled (ok : Accurate f ss) (hit : (pull ss n).testBit (atPair a b) = true) :
    n.testBit (atPair (f a) (f b)) = true := by
  have h : (takeBack Plane.across 128 n ss).testBit (atPair a (f b)) = true := by
    apply fromStrip hit
    intro z mem good
    have v := (ok z mem).2 b (((valid (ok z mem).1 a b).2.2.symm).trans good)
    unfold atPair
    omega
  apply fromStrip h
  intro z mem good
  have v := (ok z mem).2 a (((valid (ok z mem).1 a (f b)).2.1.symm).trans good)
  unfold atPair
  omega

structure View where
  f : Cell → Cell
  strips : List Strip
  ok : Accurate f strips
  auto : ∃ g, LineAutomorphism f g
  center : f 62 = 62
  fixed : ∀ i, f i ∈ guards ↔ i ∈ guards

def code (key : Nat) (p : Cell) : Cell :=
  ⟨(Nat.land (Nat.shiftRight key (Nat.mul 7 p.val)) 127)%125, Nat.mod_lt _ (by decide)⟩

noncomputable def view (key : Nat) (ms : List CubeMove) (s : List Strip)
    (h : (∀ p, act ms p = code key p) ∧ Accurate (code key) s ∧
      code key 62 = 62 ∧ ∀ p, code key p ∈ guards ↔ p ∈ guards) : View :=
  ⟨code key,s,h.2.1,by rw [← funext h.1]; exact reversible ms,h.2.2.1,h.2.2.2⟩

theorem rotate (v : View) (report : SafePair (v.f a) (v.f b) (v.f c) n) :
    SafePair a b c (pull v.strips n) := by
  intro r u h
  have ans := report _ _ (pulled v.ok h)
  obtain ⟨g,iso⟩ := v.auto
  apply mapAnswer iso.symm
  rw [on_map iso]
  have e : On guards ∘ g = On guards := by
    funext i; apply propext
    change g i ∈ guards ↔ i ∈ guards
    rw [← v.fixed (g i),iso.right]
  rw [e]
  simpa only [List.map_cons,List.map_nil,v.center] using ans

abbrev Batch := List (View × List Device)

def collect (a b c : Cell) : Batch → Nat
  | [] => 0
  | (v,d) :: rest => Nat.lor (pull v.strips (power (v.f a) (v.f b) (v.f c) d)) (collect a b c rest)

theorem collected (a b c : Cell) (batch : Batch) : SafePair a b c (collect a b c batch) := by
  induction batch with
  | nil => exact Triple.empty
  | cons x xs ih =>
    obtain ⟨v,d⟩ := x
    exact Double.combine (rotate v (generate _ _ _ d)) ih

end Cube5.QuietPlans

#print axioms Cube5.QuietPlans.collected

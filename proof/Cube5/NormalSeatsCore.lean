import Cube5.CenterPushNSeats
import Cube5.NetStampSingleFast
import Cube5.NetStampRows

namespace Cube5.NormalSeats
open Delay Packed Network NetStamp CenterPushN Book

/-- A nonempty column for each Boolean word supplies the witnesses for the wiring. -/
def columns (f : Cell → Nat) : List Cell → Nat → Bool
  | [], m => !(Nat.beq m 0)
  | p :: ps, m =>
    let yes := Nat.land m (f p)
    columns f ps yes && columns f ps (Nat.xor m yes)

private theorem available {f : Cell → Nat} {ds : List Cell} {m : Nat}
    (ok : columns f ds m = true) (w : Word) :
    ∃ i, m.testBit i = true ∧ ∀ p ∈ ds, (f p).testBit i = w p := by
  induction ds generalizing m with
  | nil =>
    by_cases pos : ∃ i, m.testBit i = true
    · exact ⟨pos.choose,pos.choose_spec,by simp⟩
    have zero : m = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have no := Bool.eq_false_iff.mpr (fun e : m.testBit i = true => pos ⟨i,e⟩)
      simp [no]
    simp [columns,zero] at ok
  | cons p ps ih =>
    rw [columns] at ok
    rw [Bool.and_eq_true] at ok
    cases want : w p with
    | true =>
      obtain ⟨i,h,v⟩ := ih ok.1
      change (m &&& f p).testBit i = true at h
      rw [Nat.testBit_and,Bool.and_eq_true] at h
      exact ⟨i,h.1,List.forall_mem_cons.mpr ⟨h.2.trans want.symm,v⟩⟩
    | false =>
      obtain ⟨i,h,v⟩ := ih ok.2
      change (m ^^^ (m &&& f p)).testBit i = true at h
      rw [Nat.testBit_xor,Nat.testBit_and] at h
      have both : m.testBit i = true ∧ (f p).testBit i = false := by
        cases ma : m.testBit i <;> cases va : (f p).testBit i <;> simp_all
      exact ⟨i,both.1,List.forall_mem_cons.mpr ⟨both.2.trans want.symm,v⟩⟩

def accepts (f : Cell → Nat) (s : Nat) (ds : List Cell) : Bool :=
  ds.all (fun p => bit s p.val) && columns f ds 18446744073709551615

def Valid (ys : List Cell) (f : Cell → Nat) (s : Nat) : Prop :=
  ∀ ds, accepts f s ds = true → Answer (On (ds ++ [91,62])) (On ys)

theorem certify (ys : List Cell) (z : Cell) (cs : List Stamp) (a b l w n : Nat)
    (roots : List Cell) (s e r t : Nat)
    (ok : faster [91,62] ys z cs a b l w n roots s e r = true ∧
      (Rows.stampMask cs ||| lineMask roots) = t) :
    Valid ys (wires a b l w n).bits t := by
  intro ds test
  have result := submit [91,62] ys z cs a b l w n roots s e r ok.1
  apply result ds
  · intro p hp
    have member := List.all_eq_true.mp (Bool.and_eq_true_iff.mp test).1 p hp
    rw [bitEq,← ok.2,Rows.stampMask_eq,← or_mask,lineMask_spec] at member
    exact member
  · intro wanted
    obtain ⟨i,_,agree⟩ := available (Bool.and_eq_true_iff.mp test).2 wanted
    exact ⟨i,agree⟩

def move (k : Nat) (x : Cell) : Cell :=
  ⟨(Nat.land (Nat.shiftRight k (Nat.mul 7 x.val)) 127)%125,Nat.mod_lt _ (by decide)⟩

def Good (k : Nat) : Prop := (∃ g, LineAutomorphism (move k) g) ∧
  move k 91 = 91 ∧ move k 62 = 62 ∧ base ∘ move k = base

theorem verifyMove (k : Nat) (ms : List CubeMove)
    (check : (∀ p, act ms p = move k p) ∧ move k 91 = 91 ∧ move k 62 = 62 ∧
      (∀ p, base (move k p) ↔ base p)) : Good k := by
  obtain ⟨g,v⟩ := reversible ms
  rw [funext check.1] at v
  exact ⟨⟨g,v⟩,check.2.1,check.2.2.1,funext fun p => propext (check.2.2.2 p)⟩

theorem equiv {a b : Marks} {f g : Cell → Cell} (iso : LineAutomorphism f g)
    (save : Answer a b) : Answer (a ∘ f) (b ∘ f) := by
  rcases save with all | ⟨p,fresh,defense⟩
  · exact .inl fun q h => all (f q) h
  have openCell : Free (a ∘ f) (b ∘ f) (g p) := by
    unfold Free
    simpa only [Function.comp_apply,iso.right] using fresh
  have extend : Put b p ∘ f = Put (b ∘ f) (g p) := by
    funext q
    apply propext
    exact or_congr ⟨fun h => (iso.left q).symm.trans (congrArg g h),
      fun h => (congrArg f h).trans (iso.right p)⟩ Iff.rfl
  have secure := defense.relabel iso
  rw [extend] at secure
  exact .inr ⟨g p,openCell,secure⟩

abbrev Full (x y p : Cell) := Answer (On [p,x,y,91,62]) base
abbrev Secured (x y : Cell) (m : Nat) := Single.Report [x,y,91,62] pieces m

theorem reverse {k : Nat} (iso : Good k) (x y p : Cell)
    (h : Full (move k x) (move k y) (move k p)) : Full x y p := by
  obtain ⟨⟨g,aut⟩,a,b,c⟩ := iso
  have mapped : On [move k p,move k x,move k y,91,62] ∘ move k = On [p,x,y,91,62] := by
    rw [show [move k p,move k x,move k y,91,62] = [p,x,y,91,62].map (move k) by simp [a,b]]
    funext q
    apply propext
    change move k q ∈ [p,x,y,91,62].map (move k) ↔ q ∈ [p,x,y,91,62]
    constructor
    · intro h
      obtain ⟨r,hr,e⟩ := List.mem_map.mp h
      have same : r = q := by simpa only [aut.left] using congrArg g e
      exact same ▸ hr
    exact fun h => List.mem_map.mpr ⟨q,h,rfl⟩
  have w := equiv aut h
  change Answer (On [move k p,move k x,move k y,91,62] ∘ move k) (base ∘ move k) at w
  rwa [mapped,c] at w

theorem singleton {x y p : Cell} (ok : Full x y p) : Secured x y (2^p.val) := by
  intro q hit
  change (2^p.val).testBit q.val = true at hit
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at hit
  exact (Fin.ext hit : p = q) ▸ ok

theorem deliver {f : Cell → Nat} {s k : Nat} (proof : Valid pieces f s) (iso : Good k)
    (x y p : Cell) (ok : accepts f s [move k p,move k x,move k y] = true) :
    Secured x y (2^p.val) :=
  singleton (reverse iso x y p (proof _ ok))

end Cube5.NormalSeats
#print axioms Cube5.NormalSeats.deliver


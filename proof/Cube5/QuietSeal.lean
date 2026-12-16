import Cube5.QuietOrbit

namespace Cube5.QuietPlans
open NetStamp NetStamp.Rows NetStamp.Triple Network QuadMask Packed Delay CenterTriangle

set_option maxHeartbeats 2400000
set_option maxRecDepth 3000
set_option exponentiation.threshold 50000

structure Axis where
  i : Cell
  p : Plane
  valid : fastChecked (2^125-1) p = true ∧ p.single = lineMask [i]

def test (k : Nat) : List Axis → Nat
  | [] => Nat.sub (Nat.shiftLeft 1 16384) 1
  | v :: vs =>
    let t := test k vs
    bif bit k v.i.val then t else Nat.land t (Nat.lor v.p.across v.p.down)

structure Risk where
  axes : List Axis
  h : Cell
  line : List Cell
  proven : line ∈ lines ∧ h ∉ guards ∧ line ⊆ h :: axes.map Axis.i

def flags (k : Nat) : List Risk → Nat
  | [] => 0
  | v :: vs => Nat.lor (test k v.axes) (flags k vs)

variable {a b c i j r u : Cell} {ls : List Cell} {n m : Nat}

theorem test_ok {vs : List Axis} (hit : (test (lineMask ls) vs).testBit (atPair r u) = true) :
    vs.map Axis.i ⊆ u :: r :: ls := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨checked',eq⟩ := v.valid
    rw [fastChecked_eq] at checked'
    obtain ⟨_,row,col⟩ := valid checked' r u
    rw [test,bitEq] at hit
    simp only [List.map_cons,List.cons_subset]
    cases e : (lineMask ls).testBit v.i.val with
    | true =>
      rw [e,cond_true] at hit
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((lineMask_spec _ _).mp e)),ih hit⟩
    | false =>
      rw [e,cond_false] at hit
      change (test (lineMask ls) vs &&& (v.p.across ||| v.p.down)).testBit _ = true at hit
      rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,row,col,Bool.or_eq_true] at hit
      refine ⟨?_,ih hit.1⟩
      have t := hit.2
      simp only [bitRow,eq,lineMask_spec,List.mem_singleton] at t
      rcases t with h|h <;> simp [h]

private theorem open_cell (xs : List Cell) (len : xs.length = 6) :
    ∃ w, Free (On xs) goal w := by
  apply Classical.byContradiction
  intro no
  have inc : List.finRange 125 ⊆ xs ++ guards := by
    intro i _
    by_cases t : i ∈ xs
    · exact List.mem_append_left _ t
    exact List.mem_append_right _ (Classical.byContradiction (fun e => no ⟨i,t,e⟩))
  have lim := cover_length (l := List.finRange 125) (by decide +kernel) inc
  simp [len,guards] at lim

theorem no_risk {vs : List Risk} (len : ls.length = 4)
    (hit : (flags (lineMask ls) vs).testBit (atPair r u) = true)
    (quiet : Quiet (On (u :: r :: ls)) goal) : False := by
  induction vs with
  | nil => simp [flags] at hit
  | cons v vs ih =>
    change (test (lineMask ls) v.axes ||| flags (lineMask ls) vs).testBit _ = true at hit
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with hit|h
    · have sub := test_ok hit
      obtain ⟨inLines,free,part⟩ := v.proven
      have attack : Win (Put (On (u :: r :: ls)) v.h) :=
        ⟨v.line,inLines,fun i hi => (List.mem_cons.mp (part hi)).imp_right (fun h => sub h)⟩
      by_cases held : v.h ∈ u :: r :: ls
      · obtain ⟨q,fq⟩ := open_cell (u :: r :: ls) (by simp [len])
        apply quiet q fq
        apply win_mono _ attack
        intro i hi
        exact .inr (hi.elim (fun e => e.symm ▸ held) id)
      exact quiet v.h ⟨held,free⟩ attack
    exact ih h

def Triangle : Nat → Nat
  | 0 => 0
  | x+1 => Nat.lor (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 x) 1) (128*x)) (Triangle x)

theorem low {k : Nat} (h : u.val < r.val) (hr : r.val < k) :
    (Triangle k).testBit (atPair r u) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    change ((((1 <<< k)-1) <<< (128*k)) ||| Triangle k).testBit _ = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases e : k = r.val
    · left
      rw [Nat.testBit_shiftLeft,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
      simp only [atPair,Bool.and_eq_true,decide_eq_true_eq]
      omega
    exact .inr (ih (by omega))

structure Scope where
  tint : Bool
  threshold : Nat
  support : Nat
  broad : ∀ i, Extra i → (color i = tint → threshold ≤ level i) → bit support i.val = true

def admits (sc : Scope) (as : List Cell) (p : Plane) : Prop :=
  (∃ x ∈ as, color x = sc.tint ∧ level x = sc.threshold) ∧
  fastChecked (2^125-1) p = true ∧
  p.single = (sc.support ^^^ (sc.support &&& lineMask as))

instance (sc : Scope) (as : List Cell) (p : Plane) : Decidable (admits sc as p) := by
  unfold admits; infer_instance

theorem present {sc : Scope} {p : Plane} (ok : admits sc ls p) (e : Eligible ls i) :
    bitRow p i = true := by
  obtain ⟨⟨x,hx,tint,level'⟩,_,single⟩ := ok
  have t := sc.broad i e.1 (by rw [← tint,← level']; exact e.2.2 _ hx)
  rw [bitEq] at t
  rw [bitRow,single,Nat.testBit_xor,Nat.testBit_and,t]
  have out : (lineMask ls).testBit i.val = false := by
    exact Bool.eq_false_iff.mpr (fun v => e.2.1 ((lineMask_spec _ _).mp v))
  rw [out]; rfl

def More (a b c : Cell) (n : Nat) : Prop :=
  ∀ r u, n.testBit (atPair r u) = true → Holds [u,r,a,b,c]

theorem one (h : Holds [u,r,a,b,c]) : More a b c (Nat.shiftLeft 1 (atPair r u)) := by
  intro i j hit
  change (1 <<< atPair r u).testBit _ = true at hit
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at hit
  unfold atPair at hit
  have ei : i = r := Fin.ext (by omega)
  have ej : j = u := Fin.ext (by omega)
  rwa [ei,ej]

theorem addMore (x : More a b c n) (y : More a b c m) : More a b c (n ||| m) := by
  intro i j h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (x i j) (y i j)

theorem blank : More a b c 0 := by intro i j h; simp at h

def need (p : Plane) := Nat.land (Nat.land p.across p.down) (Triangle 125)

theorem finish (a b c : Cell) (sc : Scope) (p : Plane) (ds : List Risk)
    (main : SafePair a b c n) (last : More a b c m)
    (pass : admits sc [a,b,c] p ∧
      need p &&& (n ||| m ||| flags (lineMask [a,b,c,62]) ds) = need p) : Covers [a,b,c] := by
  obtain ⟨good,full⟩ := pass
  have fit := good.2.1
  rw [fastChecked_eq] at fit
  have lower (r u) (hr : Eligible [a,b,c] r) (hu : Eligible [a,b,c] u) (lt : u.val < r.val) :
      Holds [u,r,a,b,c] := by
    obtain ⟨_,row,col⟩ := valid fit r u
    have hit : (need p).testBit (atPair r u) = true := by
      change (p.across &&& p.down &&& Triangle 125).testBit _ = true
      rw [Nat.testBit_and,Nat.testBit_and,row,col,present good hr,present good hu,low lt r.isLt]
      rfl
    rw [← full,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,
      Bool.or_eq_true] at hit
    rcases hit.2 with (x|y)|z
    · exact fun _ => main r u x
    · exact last r u y
    exact fun quiet => False.elim (no_risk rfl z quiet)
  intro r u hr hu ne
  by_cases lt : u.val < r.val
  · exact lower _ _ hr hu lt
  have opposite : r.val < u.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt lt) (fun eq => ne (Fin.ext eq))
  apply switch _ (lower u r hu hr opposite)
  intro i; simp only [List.mem_cons,or_assoc,or_left_comm,or_comm]

end Cube5.QuietPlans
#print axioms Cube5.QuietPlans.finish

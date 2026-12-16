import Cube5.NetStampDouble

namespace Cube5.NetStamp.Triple
set_option exponentiation.threshold 20000
open Network Packed QuadMask Delay Rows

def mix (x r u : Cell) (a b c : Bool) (f : Word) :=
  ((a && f x) ^^ (b && f r)) ^^ (c && f u)

def bits (x : Cell) (a b c : Bool) (m : Plane) :=
  ((if a && bitRow m x then 2^16384-1 else 0) ^^^ (if b then m.across else 0)) ^^^
    (if c then m.down else 0)

def slice (x : Cell) (ms : Board) : Nat :=
  let row := fun a b c => Double.planeMask (bits x a b c) ms
  row true false false &&& row false true false &&& row true true false &&&
  row false false true &&& row true false true &&& row false true true &&& row true true true

private theorem xorFlipped (a b c : Bool) (h : ((a && b) ^^ c) = true) :
    (c ^^ (b && a)) = true := by
  rw [Bool.xor_comm,Bool.and_comm]; exact h

private theorem realize3 {ms : Board} {x y r : Cell}
    (h : ∀ a b c : Bool, (a || b || c) = true →
      ∃ f, Span ms f ∧ mix x y r a b c f = true) (w : Word) :
    ∃ f, Span ms f ∧ f x = w x ∧ f y = w y ∧ f r = w r := by
  have d1 : ∀ i, ∃ f, Span ms f ∧ f x = i := by
    obtain ⟨a,ha,e⟩ := h true false false rfl
    simp [mix] at e
    intro i
    exact ⟨_,add_ok (zero ms) ha i,by simp [addIf,e]⟩
  have d2 : ∀ i j, ∃ f, Span ms f ∧ f x = i ∧ f y = j := by
    obtain ⟨a,ha,ax⟩ := d1 true
    obtain ⟨b,hb,e⟩ := h (a y) true false (by simp)
    simp only [mix,Bool.true_and,Bool.false_and,Bool.xor_false] at e
    let v := addIf b a (b x)
    have vx : v x = false := by simp [v,addIf,ax]
    have vy : v y = true := xorFlipped _ _ _ e
    intro i j
    obtain ⟨f,hf,fx⟩ := d1 i
    exact ⟨_,add_ok hf (add_ok hb ha (b x)) (f y ^^ j),
        by simp [addIf,ax,fx],by change (f y ^^ ((f y ^^ j) && v y)) = j; simp [vy]⟩
  have d3 : ∀ i j k, ∃ f, Span ms f ∧ f x = i ∧ f y = j ∧ f r = k := by
    obtain ⟨a,ha,ax,ay⟩ := d2 true false
    obtain ⟨b,hb,bx,by'⟩ := d2 false true
    obtain ⟨c,hc,e⟩ := h (a r) (b r) true (by simp)
    let v := addIf (addIf c a (c x)) b (c y)
    have vx : v x = false := by simp [v,addIf,ax,bx]
    have vy : v y = false := by simp [v,addIf,ay,by']
    have vr : v r = true := by
      simp only [mix,Bool.true_and,Bool.false_and,Bool.xor_false] at e
      change (c r ^^ (c x && a r) ^^ (c y && b r)) = true
      rw [Bool.and_comm (c x),Bool.and_comm (c y),Bool.xor_assoc,Bool.xor_comm]
      exact e
    intro i j k
    obtain ⟨f,hf,fx,fy⟩ := d2 i j
    have hv : Span ms v := add_ok (add_ok hc ha _) hb _
    refine ⟨_,add_ok hf hv (f r ^^ k),?_,?_,?_⟩ <;> simp [addIf,vx,vy,vr,fx,fy]
  exact d3 (w x) (w y) (w r)

private theorem extract {f : Plane → Nat} {ms : Board} {i : Nat}
    (hit : (Double.planeMask f ms).testBit i = true) : ∃ m ∈ ms, (f m).testBit i = true := by
  induction ms with
  | nil => simp [Double.planeMask] at hit
  | cons m ms ih =>
    rw [Double.planeMask,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h | h
    · exact ⟨m,List.mem_cons_self,h⟩
    obtain ⟨n,mem,t⟩ := ih h
    exact ⟨n,List.mem_cons_of_mem _ mem,t⟩

private theorem result {x r u : Cell} {ms : Board} {dom : Nat}
    (ok : ms.all (checked dom) = true)
    (hit : (slice x ms).testBit (atPair r u) = true) :
    ∀ a b c : Bool, (a || b || c) = true →
      ∃ m ∈ ms, mix x r u a b c (bitRow m) = true := by
  simp only [slice, Nat.testBit_and,Bool.and_eq_true] at hit
  obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := hit
  intro a b c t
  have q : (Double.planeMask (bits x a b c) ms).testBit (atPair r u) = true := by
    cases a <;> cases b <;> cases c <;> first | assumption | contradiction
  obtain ⟨m,hm,v⟩ := extract q
  have spec := valid (List.all_eq_true.mp ok m hm) r u
  have small : atPair r u < 16384 := by unfold atPair; omega
  refine ⟨m,hm,?_⟩
  have full : (2^16384-1 : Nat).testBit (atPair r u) = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true small
  rw [bits,Nat.testBit_xor,Nat.testBit_xor] at v
  unfold mix
  simp only [apply_ite (fun k : Nat => k.testBit (atPair r u)),full,Nat.zero_testBit,
    spec.2.1,spec.2.2] at v
  have iteAnd : ∀ a b : Bool, (if a then b else false) = (a && b) := by decide
  simpa only [iteAnd,Bool.and_true] using v

def Report (xs ys : List Cell) (b : Board) :=
  ∀ x, Double.Report (x :: xs) ys (slice x b)

theorem compile {xs ys : List Cell} {p : Plan} (b : Board)
    (solved : Responds xs ys p.g p.roots p.ws) (ok : fits p b = true) : Report xs ys b := by
  intro x r u h
  rw [fits,fitsIn,fastChecked_eq,Bool.and_eq_true] at ok
  have take := result ok.1 h
  have inc (m : Plane) (mem : m ∈ b) (v : Cell) (inside : bitRow m v = true) :
      v ∈ Pairs.space p ∧ (active b).testBit v.val = true :=
    ⟨(lineMask_spec _ _).mp ((valid (List.all_eq_true.mp ok.1 _ mem) v v).1 inside), active_ok mem v inside⟩
  have support (v : Cell) (hv : v ∈ [u,r,x]) : v ∈ Pairs.space p ∧ (active b).testBit v.val = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · obtain ⟨m,hm,e⟩ := take false false true rfl
      exact inc m hm _ (by simpa [mix] using e)
    · obtain ⟨m,hm,e⟩ := take false true false rfl
      exact inc m hm _ (by simpa [mix] using e)
    · obtain ⟨m,hm,e⟩ := take true false false rfl
      exact inc m hm _ (by simpa [mix] using e)
  apply solved [u,r,x] (fun {_} hv => (support _ hv).1)
  intro w
  have basis : ∀ a c d : Bool, (a || c || d) = true →
      ∃ f, Span b f ∧ mix x r u a c d f = true := by
    intro a c d hit
    obtain ⟨m,hm,e⟩ := take _ _ _ hit
    exact ⟨_,includeRow hm,e⟩
  obtain ⟨f,hf,fx,fr,fu⟩ := realize3 basis w
  obtain ⟨i,_,ei⟩ := realize hf
  refine ⟨i,fun v hv => ?_⟩
  rw [← decode ok.2 v.isLt (support v hv).2,ei]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl <;> assumption

theorem certify (xs ys : List Cell) (z : Cell) (cs : List Stamp) (a d l w n : Nat)
    (roots : List Cell) (s e r : Nat) (b : Board)
    (ok : faster xs ys z cs a d l w n roots s e r = true ∧
      fitsIn (stampMask cs ||| lineMask roots) ⟨wires a d l w n,roots,payload cs⟩ b = true) :
    Report xs ys b := by
  apply compile (p := ⟨wires a d l w n,roots,payload cs⟩) b
    (submit xs ys z cs a d l w n roots s e r ok.1)
  rw [fits,Network.Pairs.space,or_mask,← stampMask_eq]
  exact ok.2

end Cube5.NetStamp.Triple
#print axioms Cube5.NetStamp.Triple.certify


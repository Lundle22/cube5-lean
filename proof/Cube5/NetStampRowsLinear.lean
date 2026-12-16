import Cube5.NetworkPairs
import Cube5.NetStampFast

namespace Cube5.NetStamp.Rows
open Network Pairs Packed QuadMask

structure Plane where
  single : Nat
  across : Nat
  down : Nat

def bitRow (m : Plane) (p : Cell) : Bool := m.single.testBit p.val

def plus (f g : Word) : Word := fun p => f p ^^ g p
def addIf (f g : Word) (b : Bool) : Word := fun p => f p ^^ (b && g p)

def Span : List Plane → Word → Prop
  | [], f => ∀ p, f p = false
  | m :: ms, f => ∃ g b, Span ms g ∧ f = addIf g (bitRow m) b

variable {ms : List Plane} {f g : Word} {x y r u : Cell}

theorem zero (ms : List Plane) : Span ms (fun _ => false) := by
  induction ms with
  | nil => intro p; rfl
  | cons m ms ih =>
    exact ⟨_,false,ih,by funext p; simp [addIf]⟩

theorem includeRow {m : Plane} (mem : m ∈ ms) : Span ms (bitRow m) := by
  induction ms with
  | nil => cases mem
  | cons a ms ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨_,true,zero ms,by funext p; simp [addIf]⟩
    exact ⟨_,false,ih h,by funext p; simp [addIf]⟩

private theorem plus_ok (hf : Span ms f) (hg : Span ms g) : Span ms (plus f g) := by
  induction ms generalizing f g with
  | nil => intro p; simp [plus,hf p,hg p]
  | cons m ms ih =>
    obtain ⟨f,a,hf,rfl⟩ := hf
    obtain ⟨g,b,hg,rfl⟩ := hg
    refine ⟨_,a ^^ b,ih hf hg,?_⟩
    funext p
    exact (show ∀ x y z a b : Bool,
      ((x ^^ (a && z)) ^^ (y ^^ (b && z))) = ((x ^^ y) ^^ ((a ^^ b) && z)) from by decide)
      (f p) (g p) (bitRow m p) a b

theorem add_ok (hf : Span ms f) (hg : Span ms g) (b : Bool) :
    Span ms (addIf f g b) := by
  cases b
  · rwa [show addIf f g false = f from by funext p; simp [addIf]]
  · exact plus_ok hf hg

def dot (x y r u : Cell) (a b c d : Bool) (f : Word) :=
  (((a && f x) ^^ (b && f y)) ^^ (c && f r)) ^^ (d && f u)

def Detects (ms : List Plane) (x y r u : Cell) : Prop :=
  ∀ a b c d : Bool, (a || b || c || d) = true →
    ∃ f, Span ms f ∧ dot x y r u a b c d f = true

private theorem xorFlipped (a b c : Bool) (h : ((a && b) ^^ c) = true) :
    (c ^^ (b && a)) = true := by
  rw [Bool.xor_comm,Bool.and_comm]; exact h

theorem full (h : Detects ms x y r u) (w : Word) :
    ∃ f, Span ms f ∧ f x = w x ∧ f y = w y ∧ f r = w r ∧ f u = w u := by
  have d1 : ∀ i, ∃ f, Span ms f ∧ f x = i := by
    obtain ⟨a,ha,e⟩ := h true false false false rfl
    simp [dot] at e
    intro i
    exact ⟨_,add_ok (zero ms) ha i,by simp [addIf,e]⟩
  have d2 : ∀ i j, ∃ f, Span ms f ∧ f x = i ∧ f y = j := by
    obtain ⟨a,ha,ax⟩ := d1 true
    obtain ⟨b,hb,e⟩ := h (a y) true false false (by simp)
    simp only [dot,Bool.true_and,Bool.false_and,Bool.xor_false] at e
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
    obtain ⟨c,hc,e⟩ := h (a r) (b r) true false (by simp)
    let v := addIf (addIf c a (c x)) b (c y)
    have vx : v x = false := by simp [v,addIf,ax,bx]
    have vy : v y = false := by simp [v,addIf,ay,by']
    have vr : v r = true := by
      simp only [dot,Bool.true_and,Bool.false_and,Bool.xor_false] at e
      change (c r ^^ (c x && a r) ^^ (c y && b r)) = true
      rw [Bool.and_comm (c x),Bool.and_comm (c y),Bool.xor_assoc,Bool.xor_comm]
      exact e
    intro i j k
    obtain ⟨f,hf,fx,fy⟩ := d2 i j
    have hv : Span ms v := add_ok (add_ok hc ha _) hb _
    refine ⟨_,add_ok hf hv (f r ^^ k),?_,?_,?_⟩ <;> simp [addIf,vx,vy,vr,fx,fy]
  obtain ⟨a,ha,ax,ay,ar⟩ := d3 true false false
  obtain ⟨b,hb,bx,by',br⟩ := d3 false true false
  obtain ⟨c,hc,cx,cy,cr⟩ := d3 false false true
  obtain ⟨d,hd,e⟩ := h (a u) (b u) (c u) true (by simp)
  let v := addIf (addIf (addIf d a (d x)) b (d y)) c (d r)
  have vx : v x = false := by simp [v,addIf,ax,bx,cx]
  have vy : v y = false := by simp [v,addIf,ay,by',cy]
  have vr : v r = false := by simp [v,addIf,ar,br,cr]
  have vu : v u = true := by
    simp only [dot,Bool.true_and] at e
    change (d u ^^ (d x && a u) ^^ (d y && b u) ^^ (d r && c u)) = true
    rw [Bool.and_comm (d x),Bool.and_comm (d y),Bool.and_comm (d r),
      Bool.xor_assoc (d u),Bool.xor_assoc (d u),Bool.xor_comm (d u)]
    exact e
  obtain ⟨f,hf,fx,fy,fr⟩ := d3 (w x) (w y) (w r)
  have hv : Span ms v := add_ok (add_ok (add_ok hd ha _) hb _) hc _
  refine ⟨_,add_ok hf hv (f u ^^ w u),?_,?_,?_,?_⟩ <;>
    simp [addIf,vx,vy,vr,vu,fx,fy,fr]

end Cube5.NetStamp.Rows

import Cube5.NetStampTripleMove
namespace Cube5.NetStamp.Project
open Network Packed QuadMask Delay Rows

def reduceRow (v : Plane) (x : Cell) (m : Plane) : Plane :=
  bif bitRow m x then
    ⟨m.single ^^^ v.single,m.across ^^^ v.across,m.down ^^^ v.down⟩
  else m

def project : List Cell → Board → Nat
  | [], ms => Double.grid ms
  | x :: xs, ms =>
    match ms.find? (fun m => bitRow m x) with
    | none => 0
    | some v => project xs (ms.map (reduceRow v x))

def Represents (ms : Board) : Prop :=
  ∀ m ∈ ms, ∀ i j, m.across.testBit (atPair i j) = bitRow m i ∧
    m.down.testBit (atPair i j) = bitRow m j

def FreeBits (ms : Board) (xs : List Cell) : Prop :=
  ∀ w : Word, ∃ f, Span ms f ∧ ∀ i ∈ xs, f i = w i

variable {ms : Board} {x r u : Cell} {v : Plane} {xs ys : List Cell}

theorem rowBit (v m : Plane) (x i : Cell) :
    bitRow (reduceRow v x m) i = addIf (bitRow m) (bitRow v) (bitRow m x) i := by
  unfold reduceRow addIf
  cases bitRow m x <;> simp [bitRow,Nat.testBit_xor]

theorem stepRep (ok : Represents ms) (hv : v ∈ ms) (x : Cell) :
    Represents (ms.map (reduceRow v x)) := by
  intro a ha i j
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ha
  rw [rowBit,rowBit]
  unfold reduceRow addIf
  cases bitRow m x <;> simp [Nat.testBit_xor,(ok m hm i j).1,(ok m hm i j).2,
    (ok v hv i j).1,(ok v hv i j).2]

private theorem recover (hv : v ∈ ms) (hit : bitRow v x = true)
    {ls : Board} (sub : ls ⊆ ms) {w : Word} (hw : Span (ls.map (reduceRow v x)) w) :
    Span ms w ∧ w x = false := by
  induction ls generalizing w with
  | nil =>
    have z : w = fun _ => false := funext hw
    rw [z]; exact ⟨zero _,rfl⟩
  | cons m ls ih =>
    obtain ⟨h,b,hg,rfl⟩ := hw
    obtain ⟨hm,tail⟩ := List.cons_subset.mp sub
    have left := ih tail hg
    have eq : bitRow (reduceRow v x m) = addIf (bitRow m) (bitRow v) (bitRow m x) :=
      funext (rowBit v m x)
    rw [eq]
    refine ⟨add_ok left.1 (add_ok (includeRow hm) (includeRow hv) _) _,?_⟩
    simp [addIf,left.2,hit]

theorem lift (hv : v ∈ ms) (hit : bitRow v x = true)
    (next : FreeBits (ms.map (reduceRow v x)) xs) : FreeBits ms (x :: xs) := by
  intro w
  obtain ⟨g,hg,ok⟩ := next (addIf w (bitRow v) (w x))
  have save := recover hv hit (ls := ms) (by simp) hg
  refine ⟨_,add_ok save.1 (includeRow hv) (w x),?_⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl | mem
  · simp [addIf,save.2,hit]
  simp [addIf,ok i mem]

private theorem getPlane {f : Plane → Nat}
    (h : (Double.planeMask f ms).testBit (atPair r u) = true) :
    ∃ m ∈ ms, (f m).testBit (atPair r u) = true := by
  induction ms with
  | nil => simp [Double.planeMask] at h
  | cons m ms ih =>
    rw [Double.planeMask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with a|b
    · exact ⟨m,List.mem_cons_self,a⟩
    obtain ⟨t,k,l⟩ := ih b
    exact ⟨t,List.mem_cons_of_mem _ k,l⟩

private theorem two : ∀ a b c d x y : Bool, (c ^^ d) = true →
    ∃ i j k : Bool, ((i ^^ (j && b)) ^^ (k && c)) = x ∧
      (((i && a) ^^ j) ^^ (k && d)) = y := by decide

theorem pair (ok : Represents ms) (hit : (Double.grid ms).testBit (atPair r u) = true) :
    FreeBits ms [u,r] := by
  rw [Double.grid,Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true] at hit
  obtain ⟨a,ha,ya⟩ := getPlane hit.1.1
  obtain ⟨t,ht,yt⟩ := getPlane hit.1.2
  obtain ⟨c,hc,yc⟩ := getPlane hit.2
  rw [(ok a ha r u).1] at ya
  rw [(ok t ht r u).2] at yt
  rw [Nat.testBit_xor,(ok c hc r u).1,(ok c hc r u).2] at yc
  intro w
  obtain ⟨i,j,k,l,v⟩ := two (bitRow a u) (bitRow t r) _ _ (w r) (w u) yc
  refine ⟨_,add_ok (add_ok (add_ok (zero ms) (includeRow ha) i) (includeRow ht) j) (includeRow hc) k,?_⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | old
  · simpa only [addIf,yt,Bool.and_true,Bool.false_xor] using v
  have eq := List.mem_singleton.mp old
  subst z
  simpa only [addIf,ya,Bool.and_true,Bool.false_xor] using l

theorem projected (ok : Represents ms) (hit : (project xs ms).testBit (atPair r u) = true) :
    FreeBits ms (xs ++ [u,r]) := by
  induction xs generalizing ms with
  | nil => exact pair ok hit
  | cons x xs ih =>
    rw [project] at hit
    split at hit
    · simp at hit
    next v h =>
      have hv := List.mem_of_find?_eq_some h
      have hx := List.find?_some h
      exact lift hv hx (ih (stepRep ok hv x) hit)

private theorem support {f : Word} (hf : Span ms f) (value : f x = true) :
    ∃ m ∈ ms, bitRow m x = true := by
  induction ms generalizing f with
  | nil => simp [hf x] at value
  | cons m ms ih =>
    obtain ⟨g,b,hg,rfl⟩ := hf
    by_cases h : bitRow m x = true
    · exact ⟨m,List.mem_cons_self,h⟩
    have off : bitRow m x = false := by simpa using h
    obtain ⟨a,k,w⟩ := ih hg (by simpa [addIf,off] using value)
    exact ⟨a,List.mem_cons_of_mem _ k,w⟩

def Report (xs ys : List Cell) (ms : Board) : Prop :=
  ∀ ds, Double.Report (ds ++ xs) ys (project ds ms)

theorem compile {p : Plan} (b : Board) (solved : Responds xs ys p.g p.roots p.ws)
    (ok : fits p b = true) : Report xs ys b := by
  intro ds r u hit
  rw [fits,fitsIn,fastChecked_eq,Bool.and_eq_true] at ok
  have rep : Represents b := fun m hm i j => (valid (List.all_eq_true.mp ok.1 _ hm) i j).2
  have free := projected rep hit
  have perm : (u :: r :: ds).Perm (ds ++ [u,r]) := (show ([u,r] ++ ds).Perm (ds ++ [u,r]) from List.perm_append_comm)
  have avail (i) (hi : i ∈ u :: r :: ds) : i ∈ Pairs.space p ∧ (active b).testBit i.val = true := by
    obtain ⟨f,hf,eq⟩ := free (fun _ => true)
    obtain ⟨m,hm,e⟩ := support hf (eq i (perm.mem_iff.mp hi))
    exact ⟨(lineMask_spec _ _).mp ((valid (List.all_eq_true.mp ok.1 _ hm) i i).1 e),active_ok hm i e⟩
  apply solved (u :: r :: ds) (fun {_} hv => (avail _ hv).1)
  intro w
  obtain ⟨f,hf,eq⟩ := free w
  obtain ⟨i,_,ei⟩ := realize hf
  refine ⟨i,fun v hv => ?_⟩
  rw [← decode ok.2 v.isLt (avail v hv).2,ei]
  exact eq _ (perm.mem_iff.mp hv)
theorem certify (xs ys : List Cell) (z : Cell) (cs : List Stamp) (a d l w n : Nat)
    (roots : List Cell) (s e r : Nat) (b : Board)
    (ok : faster xs ys z cs a d l w n roots s e r = true ∧
      fitsIn (stampMask cs ||| lineMask roots) ⟨wires a d l w n,roots,payload cs⟩ b = true) :
    Report xs ys b := by
  apply compile (p := ⟨wires a d l w n,roots,payload cs⟩) b
    (submit xs ys z cs a d l w n roots s e r ok.1)
  rw [fits,Network.Pairs.space,or_mask,← stampMask_eq]
  exact ok.2

end Cube5.NetStamp.Project
#print axioms Cube5.NetStamp.Project.certify

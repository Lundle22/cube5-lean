import Cube5.NetStampRowsExpand
import Cube5.NetStampSingleFast

namespace Cube5.NetStamp.Double
open Network Packed QuadMask Delay Rows

def planeMask (f : Plane → Nat) : Board → Nat
  | [] => 0
  | m :: ms => f m ||| planeMask f ms

def grid (b : Board) : Nat :=
  planeMask Plane.across b &&& planeMask Plane.down b &&&
    planeMask (fun m => m.across ^^^ m.down) b

def Report (xs ys : List Cell) (m : Nat) : Prop :=
  ∀ r u : Cell, m.testBit (atPair r u) = true →
    Answer (On (u :: r :: xs)) (On ys)

private theorem extract {f : Plane → Nat} {ms : Board} {i : Nat}
    (hit : (planeMask f ms).testBit i = true) : ∃ m ∈ ms, (f m).testBit i = true := by
  induction ms with
  | nil => simp [planeMask] at hit
  | cons m ms ih =>
    rw [planeMask,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h | h
    · exact ⟨m,List.mem_cons_self,h⟩
    obtain ⟨n,mem,t⟩ := ih h
    exact ⟨n,List.mem_cons_of_mem _ mem,t⟩

private theorem two : ∀ a b c d x y : Bool, (c ^^ d) = true →
    ∃ i j k : Bool, ((i ^^ (j && b)) ^^ (k && c)) = x ∧
      (((i && a) ^^ j) ^^ (k && d)) = y := by decide

theorem compileGrid {xs ys : List Cell} {p : Plan} (b : Board)
    (solved : Responds xs ys p.g p.roots p.ws)
    (ok : fits p b = true) : Report xs ys (grid b) := by
  intro r u h
  rw [grid,Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨a,ha,ya⟩ := extract h.1.1
  obtain ⟨t,ht,yt⟩ := extract h.1.2
  obtain ⟨c,hc,yc⟩ := extract h.2
  rw [fits,fitsIn,fastChecked_eq,Bool.and_eq_true] at ok
  have va := valid (List.all_eq_true.mp ok.1 a ha) r u
  have vt := valid (List.all_eq_true.mp ok.1 t ht) u r
  have vc := valid (List.all_eq_true.mp ok.1 c hc) r u
  rw [va.2.1] at ya
  rw [(valid (List.all_eq_true.mp ok.1 t ht) r u).2.2] at yt
  rw [Nat.testBit_xor,vc.2.1,vc.2.2] at yc
  have mr := (lineMask_spec _ _).mp (va.1 ya)
  have mu := (lineMask_spec _ _).mp (vt.1 yt)
  refine solved [u,r] (List.cons_subset.mpr ⟨mu,List.cons_subset.mpr ⟨mr,by simp⟩⟩) ?_
  intro w
  obtain ⟨i,j,k,l,v⟩ := two (bitRow a u) (bitRow t r) _ _ (w r) (w u) yc
  have add := add_ok (add_ok (add_ok (zero b) (includeRow ha) i) (includeRow ht) j) (includeRow hc) k
  obtain ⟨idx,_,atIndex⟩ := realize add
  refine ⟨idx,?_⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | old
  · rw [← decode ok.2 z.isLt (active_ok ht z yt),atIndex]
    simpa only [addIf,yt,Bool.and_true,Bool.false_xor] using v
  have eq := List.mem_singleton.mp old
  subst z
  rw [← decode ok.2 r.isLt (active_ok ha r ya),atIndex]
  simpa only [addIf,ya,Bool.and_true,Bool.false_xor] using l

theorem certify (xs ys : List Cell) (z : Cell) (cs : List Stamp) (a d l w n : Nat)
    (roots : List Cell) (s e r : Nat) (b : Board)
    (ok : faster xs ys z cs a d l w n roots s e r = true ∧
      fitsIn (stampMask cs ||| lineMask roots) ⟨wires a d l w n,roots,payload cs⟩ b = true) :
    Report xs ys (grid b) := by
  apply compileGrid (p := ⟨wires a d l w n,roots,payload cs⟩) b
    (submit xs ys z cs a d l w n roots s e r ok.1)
  rw [fits,Network.Pairs.space,or_mask,← stampMask_eq]
  exact ok.2

variable {xs ys : List Cell} {m n : Nat}
theorem combine (a : Report xs ys m) (b : Report xs ys n) : Report xs ys (m ||| n) := by
  intro i j t
  rw [Nat.testBit_or,Bool.or_eq_true] at t
  exact t.elim (a i j) (b i j)

theorem step (r : ∀ p, Free (On xs) (On ys) p → Answer (On (p :: xs)) (On ys))
    (h : xs.length + ys.length < 124) : Safe (On xs) (On ys) := by
  have openCell (as bs : List Cell) (few : as.length + bs.length < 125) :
      ∃ w, Free (On as) (On bs) w := by
    apply Classical.byContradiction
    intro no
    have inc : List.finRange 125 ⊆ as ++ bs := by
      intro i _
      by_cases t : i ∈ as
      · exact List.mem_append_left _ t
      exact List.mem_append_right _ (Classical.byContradiction (fun e => no ⟨i,t,e⟩))
    have lim := cover_length (l := List.finRange 125) (by decide +kernel) inc
    simp only [List.length_finRange,List.length_append] at lim
    omega
  have step (p) (free : Free (On xs) (On ys) p) :
      ¬ Win (Put (On xs) p) ∧ Answer (Put (On xs) p) (On ys) := by
    rw [put_on]
    have a := r p free
    refine ⟨?_,a⟩
    rcases a with full | ⟨_,_,can⟩
    · obtain ⟨w,hw⟩ := openCell (p :: xs) ys (by simp; omega)
      exact False.elim (full w hw)
    exact can.noWin
  obtain ⟨w,hw⟩ := openCell xs ys (by omega)
  exact Safe.of_step (fun win => (step w hw).1 (win_mono (fun _ t => .inr t) win)) (.inr step)

def space (xs ys : List Cell) := (List.finRange 125).filter fun p => decide (p ∉ xs ∧ p ∉ ys)

def enough (xs ys : List Cell) (m : Nat) :=
  let s := space xs ys
  let v := raster (lineMask s) s
  (m ||| diagonal 125) &&& v = v

private theorem off {r u : Cell} (ne : r ≠ u) (n : Nat) :
    (diagonal n).testBit (atPair r u) = false := by
  induction n with
  | zero => simp [diagonal]
  | succ n ih =>
    have diff : 128*n+n ≠ atPair r u := by
      unfold atPair
      intro eq
      apply ne
      apply Fin.ext
      omega
    simp [diagonal,Nat.testBit_or,Nat.testBit_two_pow,diff,ih]

theorem resolve (a b c : Cell) (normal : Report xs (b :: a :: ys) m)
    (complete : enough xs (b :: a :: ys) m)
    (exception : Safe (On (b :: xs)) (On (c :: a :: ys)))
    (legal : a ∉ xs ++ ys ∧ b ∉ xs ++ a :: ys ∧ c ∉ b :: xs ++ a :: ys ∧
      xs.length + ys.length < 121) : Answer (On xs) (On ys) := by
  simp only [List.mem_append,not_or] at legal
  obtain ⟨fa,fb,fc,h⟩ := legal
  refine .inr ⟨a,fa,?_⟩
  rw [put_on]
  apply step _ (by simp; omega)
  intro r fr
  by_cases eq : r = b
  · subst r
    exact .inr ⟨c,fc,by rwa [put_on]⟩
  refine .inr ⟨b,⟨fun t => fb.1 ((List.mem_cons.mp t).resolve_left (Ne.symm eq)),fb.2⟩,?_⟩
  rw [put_on]
  apply step _ (by simp; omega)
  intro u fu
  have hr : r ∈ space xs (b :: a :: ys) := List.mem_filter.mpr ⟨in_board _,decide_eq_true
    ⟨fr.1,fun t => fr.2 ((List.mem_cons.mp t).resolve_left eq)⟩⟩
  have hu : u ∈ space xs (b :: a :: ys) := List.mem_filter.mpr ⟨in_board _,decide_eq_true
    ⟨fun t => fu.1 (List.mem_cons_of_mem _ t),fu.2⟩⟩
  have ne : r ≠ u := fun e => fu.1 (List.mem_cons.mpr (.inl e.symm))
  have bit := (raster_spec _ _ _ _).mpr ⟨hr,hu⟩
  unfold enough at complete
  rw [← complete,Nat.testBit_and,Nat.testBit_or,off ne,Bool.or_false,Bool.and_eq_true] at bit
  exact normal r u bit.1

end Cube5.NetStamp.Double
#print axioms Cube5.NetStamp.Double.certify
#print axioms Cube5.NetStamp.Double.resolve

import Cube5.MixedOrbit
import Cube5.Book
import Cube5.Defenses

namespace Cube5.PickAxis
open Enter Outside MixedOrbit Packed Book

abbrev Route := Pair × List (List CubeMove)

private def merge {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | z :: zs => f z ||| merge f zs

private theorem merged {α : Type} {f : α → Nat} {xs : List α} {k : Nat} :
    (merge f xs).testBit k = true ↔ ∃ x ∈ xs, (f x).testBit k = true := by
  induction xs with
  | nil => simp [merge]
  | cons x xs ih => simp [merge,Nat.testBit_or,ih]

private def single (p q : Cell) := raster (lineMask [q]) [p]

private theorem single_spec (p q u v : Cell) :
    (single u v).testBit (128*p.val+q.val) = true ↔ p = u ∧ q = v := by
  simpa only [List.mem_singleton] using raster_spec [u] [v] p q



def images (r : Route) : Nat :=
  merge (fun ms => let p := act ms r.1.1; let q := act ms r.1.2
                   single p q ||| single q p) r.2

def complete (routes : List Route) : Bool :=
  let area := merge images routes
  openingRepresentatives.all fun p =>
    (List.finRange 125).all fun q =>
      q == p || q == 62 || area.testBit (128*p.val+q.val)

def canPlay (mask : Nat) (r : Route) : Bool :=
  let p := r.1.1
  let q := r.1.2
  let hit := fun x y : Cell => mask.testBit (128*x.val+y.val)
  decide (p ≠ q ∧ q ∉ axis ∧ p ∉ axis) && hit p q &&
    hit (CubeMove.layers.act p) (CubeMove.layers.act q) &&
    hit (CubeMove.inner.act p) (CubeMove.inner.act q)

def Answer (p q : Cell) : Prop :=
  ∃ a : Cell, a ∉ [q,p] ∧ a ∉ [62] ∧ Safe (On [q,p]) (On [a,62])

private theorem back (p q : Cell) (ms : List CubeMove)
    (hp : p ∉ axis) (hq : q ∉ axis)
    (h : Safe (On [p,q]) (On [0,62])) :
    Answer (act ms q) (act ms p) ∧ Answer (act ms p) (act ms q) := by
  obtain ⟨g,iso⟩ := reversible ms
  have center : act ms 62 = 62 := by
    clear iso
    induction ms with
    | nil => rfl
    | cons m ms ih => simp [act,m.center,ih]
  have inj {i j : Cell} (e : act ms i = act ms j) : i = j := by
    simpa only [iso.left] using congrArg g e
  have a : act ms 0 ≠ act ms p := fun e => hp (by rw [← inj e]; decide)
  have b : act ms 0 ≠ act ms q := fun e => hq (by rw [← inj e]; decide)
  have c : act ms 0 ≠ 62 := by
    intro e
    exact (by decide : (0 : Cell) ≠ 62) (inj (e.trans center.symm))
  have moved := h.relabel iso.symm
  rw [on_map iso,on_map iso] at moved
  simp only [List.map_cons,List.map_nil,center] at moved
  have swap : On [act ms q,act ms p] = On [act ms p,act ms q] := by
    funext k
    simp [On,or_comm]
  exact ⟨⟨act ms 0,by simp [a,b],by simp [c],moved⟩,
    ⟨act ms 0,by simp [a,b],by simp [c],by rw [swap]; exact moved⟩⟩

theorem outside {routes : List Route} {pairs : List Pair}
    (cover : complete routes = true) (usable : routes.all (canPlay (spread pairs)) = true)
    (one : Defenses.SingleRest) (mixed : ∀ e ∈ pairs, Defended e) : OutsideDefense := by
  apply outside_iff_five.mpr
  intro p hp
  change Safe (One p) (One 62)
  rw [one_on,one_on]
  apply short_step (by simp)
  intro q hq away
  unfold complete at cover
  have seen : (q == p || q == 62 || (merge images routes).testBit (128*p.val+q.val)) = true := List.all_eq_true.mp (List.all_eq_true.mp cover p hp) q (in_board q)
  have a : q ≠ p := by simpa using hq
  have b : q ≠ 62 := by simpa using away
  simp only [Bool.or_eq_true,beq_iff_eq,a,b,false_or] at seen
  obtain ⟨⟨⟨x,y⟩,ms⟩,entry,bit⟩ := merged.mp seen
  have pass := List.all_eq_true.mp usable _ entry
  simp only [canPlay,Bool.and_eq_true,decide_eq_true_eq] at pass
  rcases pass with ⟨⟨⟨⟨diff,ny,nx⟩,first⟩,corn⟩,mid⟩
  have ready := FamilyOpen.playPair
    (Orbit.outside (FamilyCut.outerAll Colors.one_ok (Defenses.single one))) diff ny nx
    (fromSpread mixed first) (fromSpread mixed corn) (fromSpread mixed mid)
  unfold images at bit
  obtain ⟨moves,_,image⟩ := merged.mp bit
  have plan := back x y moves nx ny ready
  simp only [Nat.testBit_or,Bool.or_eq_true,single_spec] at image
  change Answer p q
  rcases image with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact plan.2
  exact plan.1

end Cube5.PickAxis

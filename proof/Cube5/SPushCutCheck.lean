import Cube5.SPushCutGraph

noncomputable section
namespace Cube5.SPushCut

open Packed QuadMask Network Network.Pairs Delay

structure TreeCut where
    move : Move
    bs : SPush.Recipe
    safe : SPush.Works bs

def treeCut (t : Move) {bs : SPush.Recipe} (safe : SPush.Works bs) : TreeCut := ⟨t,bs,safe⟩

structure WireCut where
    move : Move
    p : Plan
    safe : SPushNet.Ready p
    choices : List Bag
    width : Nat

def wireCut (t : Move) {p : Plan} (safe : SPushNet.Ready p) (choices : List Bag) (m : Nat) :
        WireCut := ⟨t,p,safe,choices,m⟩

def trees (x y : Cell) : List TreeCut → Nat
    | [] => 0
    | h :: hs => slice (grid (shifted h.move h.bs)) x y ||| trees x y hs

def wires (x y : Cell) : List WireCut → Nat
    | [] => 0
    | h :: hs => network h.move h.p h.choices x y h.width ||| wires x y hs

def clean (ts : List TreeCut) := ts.all fun h => decide (93 ∉ h.bs.flatten)
def valid (x y : Cell) (ws : List WireCut) := ws.all fun h => legal h.move h.p h.choices x y

theorem trees_sound (x y : Cell) (ts : List TreeCut) (ok : clean ts = true) :
        OpenPair x y (trees x y ts) := by
    induction ts with
    | nil => exact vacant x y
    | cons h hs ih =>
      simp only [clean,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact merge (fromForest h.safe ok.1 h.move x y) (ih ok.2)

theorem wires_sound (x y : Cell) (ws : List WireCut) (ok : valid x y ws = true) :
        OpenPair x y (wires x y ws) := by
    induction ws with
    | nil => exact vacant x y
    | cons h hs ih =>
      simp only [valid,List.all_cons,Bool.and_eq_true] at ok
      exact merge (fromNet h.safe h.move x y h.choices h.width ok.1) (ih ok.2)

def check (x y : Cell) (m n a : Nat) (ts : List TreeCut) (ws : List WireCut) : Bool :=
    clean ts && valid x y ws && suppress m x y == n &&
        slice m x y &&& ((trees x y ts ||| wires x y ws) ||| a) == slice m x y

theorem drop {x y : Cell} {m n a : Nat} (ts : List TreeCut) (ws : List WireCut)
        (left : OpenPair x y a) (ok : check x y m n a ts ws = true) : Removes m n := by
    simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨c,v⟩,s⟩,z⟩ := ok
    exact shrink (merge (trees_sound x y ts c) (wires_sound x y ws v)) left z s

end Cube5.SPushCut

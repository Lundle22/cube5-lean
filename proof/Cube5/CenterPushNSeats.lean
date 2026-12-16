import Cube5.CenterPushNCore

namespace Cube5.CenterPushN
open CenterTriangle Book

/-- Row i contains one bit per y in the starting boards [91,i,y,62]. -/
private def masks : List Nat := [
  0,
  1329229025751065131317109360896770016,
  1329229031911749964375118273408630208,
  1329229026981750473103532345888604128,
  0,
  23716877970769282057912241004022840768,
  1677686131028653054909763399399519616,
  23217930238474852930347428220712992000,
  1334502691256314980362385070598652928,
  0,
  23051609230703115028014038368513953792,
  0,
  1334421575653453726845820561841455104,
  0,
  0,
  23716228968324286304449287209073720768,
  1666728575837698264407786340531307520,
  23217930139902668375859986029184359680,
  251833327607256487421239502934576128,
  0,
  1329229280042530234050362358850650112,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1329228000736683196605412070326796288,
  1329228322601103300565020632240095232,
  1329228159193006337801790060903792640,
  0,
  0,
  1661534994731145138655634976699056128,
  1329227995786124798867536877530906624,
  1334501422436607814430548889190793216,
  0,
  0,
  1329227995786124799876343194061897728,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1329227995784915872903807060280344576,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1329309442335980841086188033706819584,
  0,
  1666727291589679668758289321679650816,
  147573953689188040704,
  0,
  1329228000826150710390332717401112576,
  0,
  1329228471740224713998046499004481536,
  1329228313241599089104119179910316032,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0]

def chosen (x y : Cell) : Bool := (masks[x.val]?.getD 0).testBit y.val

def triples : List (List Cell) := [
  [1,6,21],
  [1,11,16],
  [2,7,17],
  [2,12,22],
  [3,8,13],
  [3,18,23],
  [5,31,109],
  [5,57,83],
  [6,7,8],
  [6,11,16],
  [6,31,81],
  [6,56,106],
  [7,12,17],
  [7,32,82],
  [7,57,107],
  [11,36,86],
  [11,61,111],
  [15,41,67],
  [15,41,119],
  [20,40,80],
  [20,40,100],
  [20,45,95],
  [20,70,120],
  [31,36,41],
  [32,37,42],
  [36,61,86]]

structure Jobs : Prop where
  seats : ∀ x y, chosen x y = true → Done [x,y,62]
  other : ∀ t ∈ triples, Done t

def mirrors : List (Cell × Cell × Cell × Cell × List CubeMove) := [
  (2,84,2,44,[.swapYZ]),
  (3,19,1,9,[.flipX,.flipY,.swapXY]),
  (15,5,5,15,[]),
  (15,109,5,119,[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),
  (16,28,8,76,[.swapYZ]),
  (17,7,7,17,[]),
  (17,13,7,11,[.flipX,.flipY,.swapXY]),
  (17,59,7,69,[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),
  (18,6,6,18,[]),
  (18,12,6,12,[.flipX,.flipY,.swapXY]),
  (18,20,6,20,[.flipX,.flipY,.swapXY]),
  (18,56,6,68,[.flipX,.flipY,.swapXY]),
  (18,68,6,56,[.flipX,.flipY,.swapXY]),
  (18,84,6,44,[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),
  (18,106,6,118,[.flipX,.flipY,.swapXY]),
  (18,112,6,112,[.flipX,.flipY,.swapXY]),
  (18,118,6,106,[.flipX,.flipY,.swapXY]),
  (18,120,6,120,[.flipX,.flipY,.swapXY]),
  (80,40,40,80,[]),
  (80,60,40,60,[.swapYZ]),
  (80,120,40,120,[.swapYZ]),
  (87,37,37,87,[]),
  (87,63,37,61,[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),
  (88,120,36,120,[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),
  (92,32,32,92,[]),
  (92,58,32,66,[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),
  (93,31,31,93,[]),
  (93,83,31,41,[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY])]

def allowed (x y : Cell) : Bool :=
  chosen x y || mirrors.any (fun m => decide (x = m.1 ∧ y = m.2.1))

abbrev Maps (ms : List CubeMove) (src tgt : List Cell) : Prop :=
  act ms 91 = 91 ∧ (∀ i ∈ pieces, act ms i ∈ pieces) ∧
  (∀ i ∈ src, act ms i ∈ tgt) ∧ (∀ i ∈ tgt, i ∈ src.map (act ms))

theorem moveDone {src tgt : List Cell} (h : Done src) (ms : List CubeMove)
    (ok : Maps ms src tgt) : Done tgt := by
  obtain ⟨g,u⟩ := reversible ms
  have saved := h.relabel u.symm
  unfold base at saved
  rw [on_map u,on_map u,List.map_cons,ok.1] at saved
  have eq : On (91 :: src.map (act ms)) = On (91 :: tgt) := by
    funext i
    apply propext
    simp only [On,List.mem_cons]
    exact or_congr Iff.rfl ⟨fun m => by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
      exact ok.2.2.1 j hj,ok.2.2.2 i⟩
  rw [eq] at saved
  apply saved.more_defense
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show i ∈ pieces.map (act ms) from hi)
  exact ok.2.1 j hj

set_option maxHeartbeats 3000000 in
private theorem flips : ∀ t ∈ mirrors,
    chosen t.2.2.1 t.2.2.2.1 = true ∧
      Maps t.2.2.2.2 [t.2.2.1,t.2.2.2.1,62] [t.1,t.2.1,62] := by
  unfold Maps
  decide +kernel

theorem obtainSeat (jobs : Jobs) {x y : Cell} (a : allowed x y = true) : Done [x,y,62] := by
  rcases Bool.or_eq_true_iff.mp a with h | h
  · exact jobs.seats x y h
  obtain ⟨t,ht,eq⟩ := List.any_eq_true.mp h
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true eq
  have k := flips _ ht
  exact moveDone (jobs.seats _ _ k.1) _ k.2

end Cube5.CenterPushN

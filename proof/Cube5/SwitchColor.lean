import Cube5.Colors

namespace Cube5.SwitchColor

/-- Rows are z layers, with x varying fastest. The final color includes all
    cells where swapping x and y agrees with identity or reflection. -/
private def palette : List (Fin 5) := [
  4,0,2,1,3,1,4,0,2,1,3,1,4,3,0,0,3,2,4,2,2,0,1,3,4,
  4,1,0,1,3,0,4,3,4,0,1,2,4,2,2,0,4,3,4,0,2,1,3,1,4,
  4,2,1,2,2,3,4,1,4,3,0,0,4,0,0,3,4,1,4,3,3,2,1,2,4,
  4,0,3,0,0,1,4,2,4,1,2,3,4,3,3,1,4,2,4,1,1,0,2,0,4,
  4,1,2,0,3,0,4,2,3,2,3,3,4,1,0,1,2,0,4,1,2,3,1,0,4]

def color (p : Cell) : Fin 5 := (palette[p.val]?).getD 4

def flip (c : Fin 5) : Fin 5 :=
  match c.val with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | _ => 4

set_option maxHeartbeats 2000000 in
private theorem stable : ∀ p ∈ List.finRange 125,
    color (Twin.reflect p) = color p ∧ color (CubeMove.swapXY.act p) = flip (color p) := by
  decide +kernel

theorem reflect (p : Cell) : color (Twin.reflect p) = color p :=
  (stable p (in_board p)).1

theorem swap (p : Cell) : color (CubeMove.swapXY.act p) = flip (color p) :=
  (stable p (in_board p)).2

/-- The five base-five digits are the multiplicities in the retained
    four-cell multiset. Compute the sum before subtracting one weight. -/
private def weight (c : Fin 5) : Nat := 5 ^ c.val

private def mask (codes : List (List Nat)) : Nat :=
  codes.foldr (fun code m => m ||| (1 <<< (code.map (fun d => 5 ^ d)).sum)) 0

private def bits := mask [
  [0,0,1,1], [0,0,3,3], [0,1,1,1], [0,1,2,3], [0,1,3,4], [0,1,4,4],
  [0,3,3,3], [1,1,1,1], [1,1,1,3], [1,1,2,2], [1,1,2,4], [1,1,3,3],
  [1,1,4,4], [1,2,2,4], [1,3,3,3], [2,2,3,3], [2,3,3,4], [2,3,4,4],
  [2,4,4,4], [3,3,3,3], [3,3,4,4], [3,4,4,4], [4,4,4,4]]

def pick (xs : List Cell) : Prop :=
  bits.testBit (((xs.map color).map weight).sum) = true

def Ready (xs : List Cell) : Prop :=
  ∀ p : Cell, ∃ y ∈ p :: xs, pick ((p :: xs).erase y)

private def covered (cs : List (Fin 5)) : Bool :=
  let value := (cs.map weight).sum
  cs.any fun c => bits.testBit (value - weight c)

private def handles (cs : List (Fin 5)) : Bool :=
  (List.finRange 5).all fun c => covered (c :: cs)

set_option maxHeartbeats 9000000 in
private theorem check : ∀ a b c d : Fin 5,
    (handles [a,b,c,d] || handles ([a,b,c,d].map flip)) = true := by
  decide +kernel

private theorem total {xs ys : List Nat} (same : xs.Perm ys) : xs.sum = ys.sum := by
  induction same with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ left right => exact left.trans right

private theorem chosen (ys : List Cell) (ok : covered (ys.map color) = true) :
    ∃ y ∈ ys, pick (ys.erase y) := by
  obtain ⟨c,mem,good⟩ := List.any_eq_true.mp ok
  obtain ⟨i,hit,rfl⟩ := List.mem_map.mp mem
  refine ⟨i,hit,?_⟩
  have perm := ((List.perm_cons_erase hit).map color).map weight
  have eq : ((ys.map color).map weight).sum =
      weight (color i) + (((ys.erase i).map color).map weight).sum := by
    simpa using total perm
  rw [eq, Nat.add_sub_cancel_left] at good
  exact good

private theorem in_palette : ∀ p ∈ List.finRange 125, color p ∈ List.finRange 5 := by
  decide +kernel

private theorem ready_of_handles (xs : List Cell) (ok : handles (xs.map color) = true) :
    Ready xs := by
  intro p
  apply chosen
  exact List.all_eq_true.mp ok (color p) (in_palette p (in_board p))

private theorem unpack {α : Type} {n : Nat} {xs : List α} (size : xs.length = n + 1) :
    ∃ a ys, xs = a :: ys ∧ ys.length = n := by
  cases xs with
  | nil => simp at size
  | cons a ys => exact ⟨a,ys,rfl,Nat.succ.inj size⟩

private theorem alternatives (cs : List (Fin 5)) (len : cs.length = 4) :
    handles cs = true ∨ handles (cs.map flip) = true := by
  obtain ⟨a,cs₁,rfl,len₁⟩ := unpack len
  obtain ⟨b,cs₂,rfl,len₂⟩ := unpack len₁
  obtain ⟨c,cs₃,rfl,len₃⟩ := unpack len₂
  obtain ⟨d,cs₄,rfl,len₄⟩ := unpack len₃
  have tail : cs₄ = [] := by simpa using len₄
  subst cs₄
  simpa only [Bool.or_eq_true] using check a b c d

/-- The chosen orientation must work for every next X cell. -/
theorem either (xs : List Cell) (len : xs.length = 4) :
    Ready xs ∨ Ready (xs.map CubeMove.swapXY.act) := by
  rcases alternatives (xs.map color) (by simp [len]) with direct | switched
  · exact .inl (ready_of_handles _ direct)
  right
  apply ready_of_handles
  have eq : color ∘ CubeMove.swapXY.act = flip ∘ color := funext swap
  rw [List.map_map, eq, ← List.map_map]
  exact switched

/-- If X already took 72, keep that mark and apply the three-color
    design to the three remaining cells other than the center. -/
def threeColor (p : Cell) : Fin 3 :=
  ⟨min p.val (Twin.reflect p).val % 3, Nat.mod_lt _ (by decide)⟩

private def threeBits := mask [[0,0,0], [0,0,1], [0,2,2], [1,1,1], [1,1,2], [2,2,2]]

private def threeWeight (c : Fin 3) : Nat := 5 ^ c.val

def three (xs : List Cell) : Prop :=
  threeBits.testBit (((xs.map threeColor).map threeWeight).sum) = true

private def triple (cs : List (Fin 3)) : Bool :=
  let value := (cs.map threeWeight).sum
  cs.any fun c => threeBits.testBit (value - threeWeight c)

private theorem tripleTest : ∀ a b c d : Fin 3, triple [a,b,c,d] = true := by
  decide +kernel

private theorem tripleAll (cs : List (Fin 3)) (len : cs.length = 4) : triple cs = true := by
  obtain ⟨a,cs₁,rfl,len₁⟩ := unpack len
  obtain ⟨b,cs₂,rfl,len₂⟩ := unpack len₁
  obtain ⟨c,cs₃,rfl,len₃⟩ := unpack len₂
  obtain ⟨d,cs₄,rfl,len₄⟩ := unpack len₃
  have tail : cs₄ = [] := by simpa using len₄
  subst cs₄
  exact tripleTest a b c d

theorem three_ok : Exchange.Design 3 three := by
  intro ys len
  obtain ⟨c,mem,good⟩ := List.any_eq_true.mp (tripleAll (ys.map threeColor) (by simp [len]))
  obtain ⟨i,hit,rfl⟩ := List.mem_map.mp mem
  refine ⟨i,hit,?_⟩
  have perm := ((List.perm_cons_erase hit).map threeColor).map threeWeight
  have eq : ((ys.map threeColor).map threeWeight).sum =
      threeWeight (threeColor i) + (((ys.erase i).map threeColor).map threeWeight).sum := by
    simpa using total perm
  rw [eq, Nat.add_sub_cancel_left] at good
  exact good

end Cube5.SwitchColor


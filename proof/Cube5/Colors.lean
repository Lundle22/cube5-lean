import Cube5.FamilyCut

namespace Cube5.Colors

/-- A digit counts how often a color is present. The sample uses at most
    four cells, so the sum of these weights has no carries in base eight. -/
private def weight {k : Nat} (c : Fin k) : Nat := 8 ^ c.val

private def mask (codes : List (List Nat)) : Nat :=
  codes.foldr (fun code m => m ||| (1 <<< (code.map (fun d => 8 ^ d)).sum)) 0

private def choose {k : Nat} (color : Cell → Fin k) (bits : Nat) (xs : List Cell) : Prop :=
  bits.testBit (((xs.map color).map weight).sum) = true

private def covered {k : Nat} (bits : Nat) (cs : List (Fin k)) : Bool :=
  let value := (cs.map weight).sum
  cs.any fun c => bits.testBit (value - weight c)

private theorem total {xs ys : List Nat} (same : xs.Perm ys) : xs.sum = ys.sum := by
  induction same with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ left right => exact left.trans right

/-- Removing a color may remove the first occurrence of a repeated cell.
    The multiset of colors changes by exactly one occurrence either way. -/
private theorem transfer {n k : Nat} (color : Cell → Fin k) (bits : Nat)
    (test : ∀ cs : List (Fin k), cs.length = n + 1 → covered bits cs = true) :
    Exchange.Design n (choose color bits) := by
  intro ys len
  obtain ⟨c,mem,good⟩ := List.any_eq_true.mp (test (ys.map color) (by simp [len]))
  obtain ⟨i,hit,rfl⟩ := List.mem_map.mp mem
  refine ⟨i,hit,?_⟩
  have perm := ((List.perm_cons_erase hit).map color).map weight
  have eq : ((ys.map color).map weight).sum =
      weight (color i) + (((ys.erase i).map color).map weight).sum := by
    simpa using total perm
  rw [eq, Nat.add_sub_cancel_left] at good
  exact good

def fiveColor (p : Cell) : Fin 4 :=
  ⟨min p.val (Twin.reflect p).val % 4, Nat.mod_lt _ (by decide)⟩

def altColor (p : Cell) : Fin 2 :=
  ⟨min p.val (CubeMove.swapXY.act (Twin.reflect p)).val % 2, Nat.mod_lt _ (by decide)⟩

/-- Lowest numeric cell index over the six coordinate permutations. -/
private def sortedRank (x y z : Nat) : Nat :=
  let low := min x (min y z)
  let high := max x (max y z)
  high + 5 * (x + y + z - low - high) + 25 * low

private def swapEnds (d : Nat) : Nat :=
  if d = 0 then 4 else if d = 4 then 0 else d

/-- The opening with X at 93 is unchanged by the six coordinate
    permutations and by swapping the two outer layers on all axes. -/
def oneColor (p : Cell) : Fin 3 :=
  let x := p.val % 5
  let y := (p.val / 5) % 5
  let z := p.val / 25
  let m := min (sortedRank x y z) (sortedRank (swapEnds x) (swapEnds y) (swapEnds z))
  ⟨(m + m / 3) % 3, Nat.mod_lt _ (by decide)⟩

private def fiveBits := mask [
  [0,0,0,0], [0,0,0,2], [0,0,0,3], [0,0,1,1], [0,0,2,3], [0,1,2,2],
  [0,1,3,3], [0,2,2,2], [0,3,3,3], [1,1,1,1], [1,1,1,2], [1,1,1,3],
  [1,1,2,3], [1,2,2,2], [1,3,3,3], [2,2,2,2], [2,2,3,3], [3,3,3,3]]

private def altBits := mask [[0,0], [1,1]]

private def oneBits := mask [[0,0,0], [0,0,1], [0,2,2], [1,1,1], [1,1,2], [2,2,2]]

def five : List Cell → Prop := choose fiveColor fiveBits
def alt : List Cell → Prop := choose altColor altBits
def one : List Cell → Prop := choose oneColor oneBits

set_option maxHeartbeats 4000000 in
private theorem fiveTest : ∀ a b c d e : Fin 4, covered fiveBits [a,b,c,d,e] = true := by
  decide +kernel

private theorem altTest : ∀ a b c : Fin 2, covered altBits [a,b,c] = true := by
  decide +kernel

private theorem oneTest : ∀ a b c d : Fin 3, covered oneBits [a,b,c,d] = true := by
  decide +kernel

private theorem unpack {α : Type} {n : Nat} {xs : List α} (size : xs.length = n + 1) :
    ∃ a ys, xs = a :: ys ∧ ys.length = n := by
  cases xs with
  | nil => simp at size
  | cons a ys => exact ⟨a,ys,rfl,Nat.succ.inj size⟩

def byPalette (palette : Cell → Fin 4) : List Cell → Prop := choose palette fiveBits

theorem palette_ok (palette : Cell → Fin 4) : Exchange.Design 4 (byPalette palette) := by
  apply transfer palette fiveBits
  intro cs len
  obtain ⟨a,cs₁,rfl,len₁⟩ := unpack len
  obtain ⟨b,cs₂,rfl,len₂⟩ := unpack len₁
  obtain ⟨c,cs₃,rfl,len₃⟩ := unpack len₂
  obtain ⟨d,cs₄,rfl,len₄⟩ := unpack len₃
  obtain ⟨e,cs₅,rfl,len₅⟩ := unpack len₄
  have tail : cs₅ = [] := by simpa using len₅
  subst cs₅
  exact fiveTest a b c d e

theorem five_ok : Exchange.Design 4 five := palette_ok fiveColor

theorem alt_ok : Exchange.Design 2 alt := by
  apply transfer altColor altBits
  intro cs len
  obtain ⟨a,cs₁,rfl,len₁⟩ := unpack len
  obtain ⟨b,cs₂,rfl,len₂⟩ := unpack len₁
  obtain ⟨c,cs₃,rfl,len₃⟩ := unpack len₂
  have tail : cs₃ = [] := by simpa using len₃
  subst cs₃
  exact altTest a b c

theorem one_ok : Exchange.Design 3 one := by
  apply transfer oneColor oneBits
  intro cs len
  obtain ⟨a,cs₁,rfl,len₁⟩ := unpack len
  obtain ⟨b,cs₂,rfl,len₂⟩ := unpack len₁
  obtain ⟨c,cs₃,rfl,len₃⟩ := unpack len₂
  obtain ⟨d,cs₄,rfl,len₄⟩ := unpack len₃
  have tail : cs₄ = [] := by simpa using len₄
  subst cs₄
  exact oneTest a b c d

theorem draw
    (main : Orbit.Reduced (Exchange.Sample [62] (Put MainFour 64) 4 five) (Put MainFour 64))
    (both : Orbit.TwinOpening)
    (alternate : Orbit.Reduced (Exchange.Sample [62,83] AxisNext.alt 2 alt) AxisNext.alt)
    (outer : Orbit.Reduced (Exchange.Sample [93] Outside.full 3 one) Outside.full)
    (mix : FamilyOpen.ReducedChoices FamilyOpen.mixed Outside.other) :
    ∀ p, DrawAt p :=
  FamilyCut.draw five_ok alt_ok one_ok main both alternate outer mix

end Cube5.Colors


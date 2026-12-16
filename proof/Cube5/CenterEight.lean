import Cube5.FamilyCut

namespace Cube5.CenterEight

/-- A digit counts how often a color is present. The sample uses at most
    four cells, so the sum of these weights has no carries in base five. -/
private def weight {k : Nat} (c : Fin k) : Nat := 5 ^ c.val

private def mask (codes : List (List Nat)) : Nat :=
  codes.foldr (fun code m => m ||| (1 <<< (code.map (fun d => 5 ^ d)).sum)) 0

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


private def table : List (Fin 8) := [
  0,1,6,1,7,6,3,4,1,1,7,4,2,4,6,6,1,4,3,1,0,6,7,6,0,
  6,3,4,1,1,3,5,1,0,1,2,0,0,1,4,5,5,0,5,3,7,5,2,3,6,
  7,4,2,4,6,2,0,0,1,4,3,0,0,0,2,2,1,0,0,4,4,2,3,2,7,
  6,1,4,3,1,5,5,0,5,3,2,1,0,0,4,3,0,1,5,1,7,3,2,5,6,
  0,6,7,6,0,7,5,2,3,6,4,2,3,2,7,7,3,2,5,6,6,7,4,7,0]

def color (p : Cell) : Fin 8 := (table[p.val]?).getD 0

private def patterns := mask [
  [0,0,0,0],[0,0,0,1],[0,0,0,5],[0,0,0,6],[0,0,1,1],[0,0,1,5],[0,0,1,6],[0,0,2,2],
  [0,0,2,3],[0,0,2,4],[0,0,2,7],[0,0,3,3],[0,0,3,4],[0,0,3,7],[0,0,4,4],[0,0,4,7],
  [0,0,5,5],[0,0,5,6],[0,0,6,6],[0,0,7,7],[0,1,1,1],[0,1,1,4],[0,1,1,7],[0,1,2,3],
  [0,1,4,4],[0,1,4,6],[0,1,5,5],[0,1,5,7],[0,1,6,6],[0,2,2,2],[0,2,2,3],[0,2,2,6],
  [0,2,4,5],[0,2,5,5],[0,2,6,7],[0,3,3,4],[0,3,3,5],[0,3,3,7],[0,3,4,7],[0,3,5,6],
  [0,3,6,6],[0,3,7,7],[0,4,4,5],[0,4,4,7],[0,4,7,7],[0,5,5,5],[0,5,7,7],[0,6,6,6],
  [1,1,1,1],[1,1,1,4],[1,1,1,7],[1,1,2,2],[1,1,2,3],[1,1,2,5],[1,1,2,6],[1,1,3,3],
  [1,1,3,5],[1,1,3,6],[1,1,4,4],[1,1,4,7],[1,1,5,5],[1,1,5,6],[1,1,6,6],[1,1,7,7],
  [1,2,2,4],[1,2,2,5],[1,2,2,7],[1,2,3,3],[1,2,4,7],[1,2,5,5],[1,2,5,6],[1,2,7,7],
  [1,3,3,3],[1,3,3,6],[1,3,4,5],[1,3,6,6],[1,3,6,7],[1,4,4,5],[1,4,4,7],[1,5,5,5],
  [1,6,6,6],[1,6,7,7],[1,7,7,7],[2,2,2,2],[2,2,2,3],[2,2,2,6],[2,2,3,3],[2,2,3,6],
  [2,2,4,4],[2,2,4,5],[2,2,4,7],[2,2,5,5],[2,2,5,7],[2,2,6,6],[2,2,7,7],[2,3,3,3],
  [2,3,3,6],[2,3,4,4],[2,3,4,6],[2,3,5,7],[2,4,4,4],[2,4,4,6],[2,4,6,6],[2,5,5,5],
  [2,5,6,6],[2,6,6,7],[2,6,7,7],[2,7,7,7],[3,3,3,3],[3,3,3,6],[3,3,4,4],[3,3,4,5],
  [3,3,4,7],[3,3,5,5],[3,3,5,7],[3,3,6,6],[3,3,7,7],[3,4,4,4],[3,4,4,6],[3,4,5,5],
  [3,4,7,7],[3,5,5,6],[3,5,5,7],[3,5,7,7],[3,6,6,6],[4,4,4,4],[4,4,4,6],[4,4,5,5],
  [4,4,5,7],[4,4,6,6],[4,4,7,7],[4,5,5,6],[4,5,5,7],[4,5,6,6],[4,5,6,7],[4,5,7,7],
  [4,6,6,7],[5,5,5,5],[5,5,6,6],[5,5,6,7],[5,5,7,7],[5,6,6,7],[6,6,6,6],[6,6,7,7],
  [6,7,7,7],[7,7,7,7]]

def pick : List Cell → Prop := choose color patterns

set_option maxHeartbeats 120000000 in
private theorem fiveTest : ∀ a b c d e : Fin 8, covered patterns [a,b,c,d,e] = true := by
  decide +kernel

private theorem unpack {α : Type} {n : Nat} {xs : List α} (size : xs.length = n + 1) :
    ∃ a ys, xs = a :: ys ∧ ys.length = n := by
  cases xs with
  | nil => simp at size
  | cons a ys => exact ⟨a,ys,rfl,Nat.succ.inj size⟩

theorem design : Exchange.Design 4 pick := by
  apply transfer color patterns
  intro cs len
  obtain ⟨a,cs₁,rfl,len₁⟩ := unpack len
  obtain ⟨b,cs₂,rfl,len₂⟩ := unpack len₁
  obtain ⟨c,cs₃,rfl,len₃⟩ := unpack len₂
  obtain ⟨d,cs₄,rfl,len₄⟩ := unpack len₃
  obtain ⟨e,cs₅,rfl,len₅⟩ := unpack len₄
  have tail : cs₅ = [] := by simpa using len₅
  subst cs₅
  exact fiveTest a b c d e

end Cube5.CenterEight

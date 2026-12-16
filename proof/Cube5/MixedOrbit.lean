import Cube5.MixedOpen
import Cube5.GridBits

namespace Cube5.MixedOrbit

open Enter Outside FamilyOpen Packed

abbrev Pair := Cell × Cell

def Defended (e : Pair) : Prop :=
  Flexible (On [124,93,e.1,e.2]) other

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

/-- A row covers all twelve images of a pair, in either order. -/
noncomputable def orbit (e : Pair) : Nat :=
  merge (fun f => single (f e.1) (f e.2) ||| single (f e.2) (f e.1)) MixedOpen.moves

noncomputable def spread (rows : List Pair) : Nat := merge orbit rows

private def freeCells := (List.finRange 125).filter fun p => p ∉ axis
private def repeated := merge (fun p => single p p) freeCells
private def universeMask := raster (lineMask freeCells) freeCells

/-- The membership test drops equal pairs. -/
def Full (rows : List Pair) : Prop :=
  spread rows ||| repeated = universeMask

noncomputable instance (rows : List Pair) : Decidable (Full rows) := by unfold Full; infer_instance

private theorem inFree {p : Cell} (outside : p ∉ axis) : p ∈ freeCells :=
  List.mem_filter.mpr ⟨in_board p,by simp [outside]⟩

private theorem included {rows : List Pair} (cert : Full rows) {p q : Cell}
    (hp : p ∉ axis) (hq : q ∉ axis) (ne : q ≠ p) :
    ∃ e ∈ rows, (orbit e).testBit (128*p.val+q.val) = true := by
  have all : universeMask.testBit (128*p.val+q.val) = true :=
    (raster_spec freeCells freeCells p q).mpr ⟨inFree hp,inFree hq⟩
  unfold Full at cert
  rw [← cert, Nat.testBit_or, Bool.or_eq_true] at all
  rcases all with hit | equal
  · exact merged.mp hit
  unfold repeated at equal
  obtain ⟨z,_,same⟩ := merged.mp equal
  obtain ⟨a,b⟩ := (single_spec p q z z).mp same
  exact (ne (b.trans a.symm)).elim

private theorem move {p q : Cell} (ok : Defended (p,q)) {f : Cell → Cell}
    (hf : f ∈ MixedOpen.moves) : Defended (f p,f q) := by
  obtain ⟨g,iso,defender,attacker⟩ := MixedOpen.stable hf
  have back {s : Marks} (fixed : s ∘ f = s) : s ∘ g = s := by
    funext j
    have eq := congrFun fixed (g j)
    simp only [Function.comp_apply,iso.right] at eq
    exact eq.symm
  have board (i j : Cell) : On [124,93,i,j] = Put (Put (On [124,93]) i) j := by
    funext k
    simp [On,Put,or_assoc,or_comm,or_left_comm]
  change Flexible (On [124,93,p,q]) other at ok
  change Flexible (On [124,93,f p,f q]) other
  have plan := ok.relabel iso.symm
  have moved (s : Marks) (i : Cell) : Put s i ∘ g = Put (s ∘ g) (f i) := by
    rw [iso.symm.put,iso.left]
  rw [board,moved,moved,back attacker,back defender,← board] at plan
  exact plan

private theorem exchange {p q : Cell} (ok : Defended (p,q)) : Defended (q,p) := by
  have swap : On [124,93,q,p] = On [124,93,p,q] := by
    funext k
    simp [On,or_assoc,or_comm,or_left_comm]
  change Flexible (On [124,93,q,p]) other
  rw [swap]
  exact ok

theorem fromSpread {rows : List Pair} (plans : ∀ e ∈ rows, Defended e)
    {p q : Cell} (seen : (spread rows).testBit (128*p.val+q.val) = true) :
    Defended (p,q) := by
  obtain ⟨⟨u,v⟩,member,hit⟩ := merged.mp seen
  unfold orbit at hit
  obtain ⟨f,hf,both⟩ := merged.mp hit
  have plan := move (plans (u,v) member) hf
  rw [Nat.testBit_or,Bool.or_eq_true,single_spec,single_spec] at both
  rcases both with ⟨e,d⟩ | ⟨e,d⟩
  · rw [e,d]; exact plan
  · rw [e,d]; exact exchange plan

theorem transfer {rows : List Pair} (cert : Full rows) (plans : ∀ e ∈ rows, Defended e)
    {p q : Cell} (hp : p ∉ axis) (hq : q ∉ axis) (ne : q ≠ p) : Defended (p,q) := by
  exact fromSpread plans (merged.mpr (included cert hp hq ne))

theorem complete {rows : List Pair} (cert : Full rows) (plans : ∀ e ∈ rows, Defended e) :
    ReducedChoices mixed other := by
  rintro _ ⟨ys,len,c,rfl⟩ _
  obtain ⟨p,q,rfl⟩ : ∃ p q, ys = [p,q] := by
    cases ys with
    | nil => simp at len
    | cons p tail =>
      cases tail with
      | nil => simp at len
      | cons q tail =>
        have empty : tail = [] := by simpa using len
        exact ⟨p,q,by rw [empty]⟩
  exact transfer (p := p) (q := q) cert plans
    (fun e => c.2 p e (by simp)) (fun e => c.2 q e (by simp))
    (Ne.symm (by simpa using c.1))

end Cube5.MixedOrbit



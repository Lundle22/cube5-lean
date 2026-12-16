import Cube5.CenterPushResumeNormal

namespace Cube5.Resume
open CenterTriangle CenterPush Delay Triangle

/-- A fixed assignment of line slots, followed by a matching for
    any additional X marks. Extra O blocks are retained. -/
structure Entry where
  xs : List Cell
  os : List Cell
  reply : Cell
  table : Table
  slots : List Cell
  roots : List Cell

namespace Entry

def Test (e : Entry) : Prop :=
  e.reply ∉ e.os ∧
  (∀ i ∈ e.slots ++ e.roots, i ∉ e.xs ∧ i ∉ e.reply :: e.os ∧
      e.table.mate i = i ∧ (e.table.left i ≠ i → i ∈ e.slots)) ∧
  (∀ i ∈ e.slots, e.table.left i = e.table.right i)

instance (e : Entry) : Decidable e.Test := by unfold Test; infer_instance

def valid (e : Entry) : Bool :=
  checked e.table e.xs (e.reply :: e.os) && decide e.Test

def Accepts (e : Entry) (x o : Marks) : Prop :=
  (∀ i, On e.os i → o i) ∧ ∃ ds, Fits e.table e.slots e.roots ds ∧
    ∀ i, x i → On e.xs i ∨ On ds i

variable {e : Entry} {x o : Marks}

theorem finished (ok : e.valid = true) (hit : e.Accepts x o) : Answer x o := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨test,out,members,privateSlot⟩ := ok
  let pool := e.slots ++ e.roots
  have room : Flexible e.table (On e.xs) (On (e.reply :: e.os)) e.slots pool
      (Along e.table pool) := by
    refine ⟨?_,fun i h => ⟨List.mem_append_left _ h,privateSlot _ h⟩,
      fun l hl _ hi _ h _ m => m.2 _ hl hi h,fun _ _ _ m => m.1⟩
    intro i hi
    obtain ⟨a,b,c,d⟩ := members i hi
    exact ⟨⟨a,b⟩,c,d⟩
  obtain ⟨more,ds,⟨inc,f,move,inj⟩,sub⟩ := hit
  have saved := flexible_standing test room (On ds) (fun _ hi => inc hi)
    ⟨f,fun i hi => ⟨(move i hi).1.1,move i hi⟩,inj⟩
  have apart := (of_decide_eq_true (show decide (Valid e.table e.xs (e.reply :: e.os)) = true
    from test)).1
  have fresh : ¬ x e.reply := fun m => (sub _ m).elim
    (fun a => apart _ a (List.mem_cons_self ..))
    (fun b => (members _ (inc b)).2.1 (List.mem_cons_self ..))
  rw [← put_on] at saved
  exact extra (.inr ⟨e.reply,⟨fresh,out⟩,saved.safe.less_attack sub⟩) more

end Entry

def Library (entries : List Entry) (x o : Marks) : Prop :=
  Reoriented (fun a b => Finish a b ∨ ∃ e ∈ entries, e.Accepts a b) x o

theorem library_sound {entries : List Entry} (ok : ∀ e ∈ entries, e.valid = true)
    {x o : Marks} (hit : Library entries x o) : Answer x o := by
  refine reorient ?_ hit
  rintro a b (original | ⟨e,m,next⟩)
  · exact finish original
  exact Entry.finished (ok _ m) next

end Cube5.Resume

import Cube5.Hall

namespace Cube5.Network
open Classical Hall
noncomputable section

abbrev Word := Cell → Bool
abbrev Agrees (xs : List Cell) (f g : Word) := ∀ i ∈ xs, f i = g i

def FreeOn (code : Word → Prop) (xs : List Cell) : Prop :=
  ∀ f : Word, ∃ g, code g ∧ Agrees xs g f

def Determines (code : Word → Prop) (input output : List Cell) : Prop :=
  ∀ f g, code f → code g → Agrees input f g → Agrees output f g

private def put (i : Cell) (b : Bool) (w : Word) : Word := fun j =>
  if j = i then b else w j

private def allWords : List Cell → List Word
  | [] => [fun _ => false]
  | i :: tail =>
    let ws := allWords tail
    ws.map (put i true) ++ ws.map (put i false)

private theorem upper (xs : List Cell) : (allWords xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    simp only [allWords,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

private theorem realize (xs : List Cell) (w : Word) :
    ∃ g ∈ allWords xs, Agrees xs g w := by
  induction xs with
  | nil => exact ⟨_,List.mem_cons_self,by simp [Agrees]⟩
  | cons i tail ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨put i (w i) g,?_,?_⟩
    · rw [allWords,List.mem_append]
      cases w i with
      | true => exact .inl (List.mem_map.mpr ⟨_,hg,rfl⟩)
      | false => exact .inr (List.mem_map.mpr ⟨_,hg,rfl⟩)
    intro j hj
    by_cases eq : j = i
    · simp [put,eq]
    simp only [put,if_neg eq]
    exact h j ((List.mem_cons.mp hj).resolve_left eq)

private theorem splitBool (f : Word → Bool) (ws : List Word) :
    (ws.filter f).length + (ws.filter (fun w => !f w)).length = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases h : f w <;> simp [h] <;> omega

private theorem lower {xs : List Cell} (nd : xs.Nodup) (ws : List Word)
    (cover : ∀ f : Word, ∃ g ∈ ws, Agrees xs g f) : 2^xs.length ≤ ws.length := by
  induction xs generalizing ws with
  | nil =>
    obtain ⟨g,h,_⟩ := cover (fun _ => false)
    exact List.length_pos_of_mem h
  | cons i tail ih =>
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp nd
    have side (b : Bool) (test : Word → Bool) (ok : ∀ w : Word, w i = b → test w = true) :
        2^tail.length ≤ (ws.filter test).length := by
      apply ih rest
      intro f
      obtain ⟨g,hg,matchAll⟩ := cover (put i b f)
      refine ⟨g,List.mem_filter.mpr ⟨hg, ok g (by simpa [put] using matchAll i List.mem_cons_self)⟩,?_⟩
      intro j hj
      have diff : j ≠ i := fun e => miss (e ▸ hj)
      simpa [put,diff] using matchAll j (List.mem_cons_of_mem i hj)
    have yes := side true (fun w => w i) (fun _ h => h)
    have no := side false (fun w => !w i) (fun w h => by simp [h])
    have both := splitBool (fun w => w i) ws
    rw [List.length_cons,Nat.pow_succ]
    omega

/-- If arbitrary independent bits on output are recoverable from input,
    there must be at least as many input cells. -/
theorem room {code : Word → Prop} {input output : List Cell}
    (nd : output.Nodup) (free : FreeOn code output)
    (recover : Determines code input output) : output.length ≤ input.length := by
  let serves (key value : Word) := code value ∧ Agrees input key value
  let decode : Word → Word := fun key =>
    if h : ∃ g, serves key g then choose h else key
  have all : ∀ f : Word, ∃ w ∈ (allWords input).map decode, Agrees output w f := by
    intro f
    obtain ⟨g,hg,agrees⟩ := free f
    obtain ⟨key,hk,k⟩ := realize input g
    have h : ∃ w, serves key w := ⟨g,hg,k⟩
    have ok : serves key (decode key) := by
      simp only [decode,dif_pos h]
      exact choose_spec h
    have same := recover _ _ ok.1 hg (fun i hi => (ok.2 i hi).symm.trans (k i hi))
    exact ⟨_,List.mem_map.mpr ⟨key,hk,rfl⟩,fun i hi => (same i hi).trans (agrees i hi)⟩
  have bound := lower nd _ all
  rw [List.length_map,upper] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

end
end Cube5.Network

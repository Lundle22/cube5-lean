import Cube5.CenterPushResume
import Cube5.CenterPushNSeats

namespace Cube5.Resume
open CenterTriangle CenterPush Delay CenterPushN

def normalStart (xs : List Cell) : Prop :=
  ∃ p a b, xs = [p,91,a,b,62] ∧ chosen a b = true

private abbrev blocked : List Cell := [91,62,33,104,24,0]

set_option maxHeartbeats 5000000 in
private theorem mask_ok :
    (∀ a ∈ blocked, ∀ b : Cell, chosen a b ≠ true) ∧
    (∀ a : Cell, ∀ b ∈ a :: blocked, chosen a b ≠ true) := by
  decide +kernel

private theorem all_valid (a b : Cell) (seat : chosen a b = true) :
    [91,a,b,62].Nodup ∧ (∀ i ∈ ([91,a,b,62] : List Cell), i ∉ pieces) := by
  have aout : a ∉ blocked := fun m => mask_ok.1 _ m _ seat
  have bout : b ∉ a :: blocked := fun m => mask_ok.2 _ _ m seat
  have a91 : (91 : Cell) ≠ a := fun e => aout (e ▸ (by decide : (91 : Cell) ∈ blocked))
  have b91 : (91 : Cell) ≠ b := fun e => bout (e ▸
    List.mem_cons_of_mem a (by decide : (91 : Cell) ∈ blocked))
  have apart {p} (m : p ∉ blocked) : p ∉ pieces :=
    fun h => m (List.mem_cons_of_mem 91 (List.mem_cons_of_mem 62 h))
  have b' : b ∉ blocked := fun m => bout (List.mem_cons_of_mem a m)
  have ne : a ≠ b := fun e => bout (List.mem_cons.mpr (.inl e.symm))
  have diff {p} (m : p ∉ blocked) : p ≠ 62 :=
    fun e => m (e.symm ▸ (by decide : (62 : Cell) ∈ blocked))
  constructor
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨⟨a91,b91,by decide⟩,⟨ne,diff aout⟩,diff b',by simp⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · decide
    · exact apart aout
    · exact apart b'
    · decide

private theorem seat_ok {a b} (seat : chosen a b = true) :
    CenterSet base [91,a,b,62] ∧ Quiet (On [91,a,b,62]) base := by
  obtain ⟨nd,apart⟩ := all_valid a b seat
  have short : ¬ Win (On [91,a,b,62]) := on_short (by simp)
  refine ⟨⟨nd,by simp,apart,short⟩,?_⟩
  rintro p fp ⟨l,hl,full⟩
  have loc : ∀ q ∈ ([91,a,b,62] : List Cell), q ∈ l := by
    intro q member
    apply Classical.byContradiction
    intro miss
    let xs := ([91,a,b,62] : List Cell)
    have inc : l ⊆ p :: xs.erase q := by
      intro i hi
      exact List.mem_cons.mpr ((full i hi).imp_right (fun m =>
        nd.mem_erase_iff.mpr ⟨fun e => miss (e ▸ hi),m⟩))
    have bound := cover_length (line_cells l hl).2 inc
    rw [List.length_cons,List.length_erase_of_mem member,(line_cells l hl).1] at bound
    contradiction
  have aligned : l = [4,33,62,91,120] := by
    apply Classical.byContradiction
    intro diff
    exact (by decide : (91 : Cell) ≠ 62) (lines_intersect_at_most_once hl
      (show [4,33,62,91,120] ∈ lines by decide +kernel) diff
      (loc 91 (by simp)) (by simp) (loc 62 (by simp)) (by simp))
  have hit : base 33 := by unfold base pieces On; decide
  exact (full 33 (aligned.symm ▸ (by simp : (33 : Cell) ∈ [4,33,62,91,120]))).elim
    (fun e => fp.2 (e ▸ hit)) (fun m => apart _ m hit)

theorem normal {leaf : Pred} {r : Rule} (verify : ∀ {x o}, leaf x o → Answer x o)
    (jobs : Remaining leaf r normalStart base)
    (extras : ∀ t ∈ triples, Done t) : Jobs := by
  refine ⟨?_,extras⟩
  intro a b seat
  obtain ⟨s,calm⟩ := seat_ok seat
  exact begin_at verify jobs s (by simp) calm (fun p _ => ⟨p,a,b,rfl,seat⟩)

end Cube5.Resume

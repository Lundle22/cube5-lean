import Cube5.SharpOpening

namespace Cube5.CenterTriangle.Sharp
open Delay Orbit AxisNext Book

abbrev defense := Put (On [91,33,0]) 24

def blocks : List (List Cell × Cell) := [
  ([26,31,36,46,62],41),
  ([5,31,57,62,109],83),
  ([12,31,37,62,87],112),
  ([31,37,62,87,112],12),
  ([10,31,62,88,114],36),
  ([26,31,41,46,62],36),
  ([12,31,62,87,112],37),
  ([25,31,43,49,62],37),
  ([22,31,62,82,102],42),
  ([25,31,37,49,62],43),
  ([26,31,36,41,62],46),
  ([31,57,62,67,72],52),
  ([31,58,62,66,70],54),
  ([6,31,62,81,106],56),
  ([31,50,62,68,74],56),
  ([5,31,62,83,109],57),
  ([31,52,62,67,72],57),
  ([31,61,62,63,64],60),
  ([31,60,62,63,64],61),
  ([31,60,61,62,64],63),
  ([31,60,61,62,63],64),
  ([31,52,57,62,72],67),
  ([31,50,56,62,74],68),
  ([31,54,58,62,66],70),
  ([31,52,57,62,67],72),
  ([6,31,56,62,106],81),
  ([22,31,42,62,102],82),
  ([12,31,37,62,112],87),
  ([10,31,36,62,114],88),
  ([22,31,42,62,82],102),
  ([6,31,56,62,81],106),
  ([5,31,57,62,83],109),
  ([14,31,38,62,86],110),
  ([10,31,36,62,88],114),
  ([2,31,32,62,92],122),
  ([31,32,62,92,122],2),
  ([31,57,62,83,109],5),
  ([31,56,62,81,106],6),
  ([31,36,62,88,114],10),
  ([31,38,62,86,110],14),
  ([31,42,62,82,102],22),
  ([31,37,43,49,62],25),
  ([31,36,41,46,62],26),
  ([2,31,62,92,122],32),
  ([14,31,62,86,110],38),
  ([25,31,37,43,62],49),
  ([31,56,62,68,74],50),
  ([31,54,62,66,70],58),
  ([31,54,58,62,70],66),
  ([31,50,56,62,68],74),
  ([14,31,38,62,110],86),
  ([2,31,32,62,122],92)]

def Respond (e : List Cell × Cell) : Prop :=
  Answer (On (104 :: e.1)) (Put defense e.2)

abbrev Late := ∀ e ∈ blocks, Respond e

/- The opening holds both 31 and 62. A line filled by four of the five
    X marks must use one of them. Every possible union appears in blocks. -/
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3500000 in
private theorem lookup : ∀ l ∈ lines, ∀ h ∈ l, (∀ i ∈ l, i ∉ [0,24,33,91,104]) →
    h ≠ 62 → h ≠ 31 → (62 ∈ l ∨ 31 ∈ l) →
    (blocks.any fun e => decide (e.2 = h ∧ e.1.Nodup ∧ e.1.length = 5 ∧
      ∀ i ∈ e.1, i = 62 ∨ i = 31 ∨ (i ∈ l ∧ i ≠ h))) = true := by
  decide +kernel

theorem lateAnswer (ready : Late) {xs : List Cell} (s : CenterSet defense xs)
    (len : xs.length = 5) (held : 31 ∈ xs) {h : Cell}
    (g : Gap (On xs) defense h) (legal : Free (On xs) (Put defense h) 104) :
    Answer (On (104 :: xs)) (Put defense h) := by
  obtain ⟨l,hl,fill⟩ := g.2
  have inside : h ∈ l := by
    apply Classical.byContradiction
    intro miss
    exact s.clear ⟨l,hl,fun i hi => (fill i hi).resolve_left (fun e => miss (e ▸ hi))⟩
  have clear : ∀ i ∈ l, i ∉ [0,24,33,91,104] := by
    intro i hi hit
    have split : defense i ∨ i = 104 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
      simp only [defense,Put,On,List.mem_cons,List.not_mem_nil,or_false]
      exact hit.elim (fun m => .inl (.inr (.inr (.inr m)))) (fun rest =>
        rest.elim (fun m => .inl (.inl m)) (fun rest =>
          rest.elim (fun m => .inl (.inr (.inr (.inl m)))) (fun rest =>
            rest.elim (fun m => .inl (.inr (.inl m))) Or.inr)))
    rcases fill i hi with rfl | used
    · exact split.elim g.1.2 (fun m => legal.2 (.inl m.symm))
    · exact split.elim (s.apart i used) (fun m => legal.1 (m ▸ used))
  have must : 62 ∈ l ∨ 31 ∈ l := by
    apply Classical.byContradiction
    intro no
    have diff : (31 : Cell) ≠ 62 := by decide
    have bound : l.length ≤ (h :: (xs.erase 62).erase 31).length := by
      apply cover_length (line_cells _ hl).2
      intro i hi
      refine List.mem_cons.mpr ((fill i hi).imp_right fun m => ?_)
      exact (List.mem_erase_of_ne (fun e : i = 31 => no (.inr (e ▸ hi)))).mpr
        ((List.mem_erase_of_ne (fun e : i = 62 => no (.inl (e ▸ hi)))).mpr m)
    rw [List.length_cons,List.length_erase_of_mem ((List.mem_erase_of_ne diff).mpr held),
      List.length_erase_of_mem s.center,len,(line_cells _ hl).1] at bound
    contradiction
  obtain ⟨e,mem,test⟩ := List.any_eq_true.mp (lookup l hl h inside clear
    (fun m => g.1.1 (m.symm ▸ s.center)) (fun m => g.1.1 (m.symm ▸ held)) must)
  obtain ⟨eq,nd,n,sub⟩ := of_decide_eq_true test
  have same := sameMarks nd (n.trans len.symm) (fun i m =>
    (sub i m).elim (fun a => a.symm ▸ s.center) (fun w => w.elim
      (fun a => a.symm ▸ held) (fun pair => (fill i pair.1).resolve_left pair.2)))
  have good := ready e mem
  unfold Respond at good
  rw [eq,← put_on,same,put_on] at good
  exact good

end Cube5.CenterTriangle.Sharp

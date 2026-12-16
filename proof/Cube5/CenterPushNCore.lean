import Cube5.SharpRoute

namespace Cube5.CenterPushN
open CenterTriangle CenterTriangle.Sharp AxisNext Delay Book

abbrev pieces : List Cell := [33,104,24,0]
abbrev base := On pieces

private theorem final : Put base 91 = goal := by
  have ok : ∀ i : Cell, Put base 91 i ↔ goal i := by
    unfold goal base pieces On Put
    decide +kernel
  exact funext fun i => propext (ok i)

private theorem noWin (p : Cell) : ¬ Win (Put base p) := by
  have calm : Quiet base (On []) := Certificate.protected_quiet (by decide +kernel)
  by_cases hit : base p
  · exact fun w => calm 62 ⟨by unfold base pieces On; decide,by simp [On]⟩
      (win_mono (fun _ h => .inr (h.elim (fun e => e.symm ▸ hit) id)) w)
  exact calm p ⟨hit,by simp [On]⟩

def Done (t : List Cell) : Prop := Safe (On (91 :: t)) base

def LineUse (x y : Cell) : Prop :=
  ∀ l ∈ lines, (∀ i ∈ l, ¬ goal i) → ∀ h ∈ l, h ≠ 62 →
    (62 ∈ l ∨ (x ∈ l ∧ y ∈ l ∧ x ≠ h ∧ y ≠ h)) →
    ∃ t : List Cell, t.length = 3 ∧ t.Nodup ∧
      (∀ i ∈ t, i ∈ l ∧ i ≠ h) ∧ Done t

private theorem delay {x y : Cell} (service : LineUse x y) (nx : x ≠ 62) (ny : y ≠ 62)
    {xs : List Cell} (s : CenterSet base xs) (len : xs.length = 5)
    (held : [x,y,62] ⊆ xs) {h : Cell} (gap : Gap (On xs) base h)
    (legal : Free (On xs) (Put base h) 91) :
    Answer (On (91 :: xs)) (Put base h) := by
  obtain ⟨l,hl,fill⟩ := gap.2
  have inH : h ∈ l := by
    apply Classical.byContradiction
    intro miss
    exact s.clear ⟨l,hl,fun i hi => (fill i hi).resolve_left (fun e => miss (e ▸ hi))⟩
  have live (i : Cell) (hi : i ∈ l) : ¬ goal i := by
    rw [← final]
    intro old
    rcases old with rfl | old
    · exact (fill 91 hi).elim (fun e => legal.2 (.inl e)) legal.1
    exact (fill i hi).elim (fun e => gap.1.2 (e ▸ old)) (fun m => s.apart i m old)
  have extra (off : 62 ∉ l) (i : Cell) (mem : i ∈ xs) (ne : i ≠ 62) : i ∈ l := by
    apply Classical.byContradiction
    intro miss
    have sub : l ⊆ h :: (xs.erase 62).erase i := by
      intro j hj
      refine List.mem_cons.mpr ((fill j hj).imp_right fun m => ?_)
      exact (s.distinct.erase 62).mem_erase_iff.mpr ⟨fun e => miss (e ▸ hj),
        s.distinct.mem_erase_iff.mpr ⟨fun e => off (e ▸ hj),m⟩⟩
    have wrong := cover_length (line_cells l hl).2 sub
    rw [List.length_cons,List.length_erase_of_mem (s.distinct.mem_erase_iff.mpr ⟨ne,mem⟩),
      List.length_erase_of_mem s.center,len,(line_cells l hl).1] at wrong
    contradiction
  have useful : 62 ∈ l ∨ (x ∈ l ∧ y ∈ l ∧ x ≠ h ∧ y ≠ h) := by
    by_cases has : 62 ∈ l
    · exact .inl has
    have xx := held (show x ∈ [x,y,62] by simp)
    have yy := held (show y ∈ [x,y,62] by simp)
    exact .inr ⟨extra has x xx nx,extra has y yy ny,fun e => gap.1.1 (e ▸ xx),
      fun e => gap.1.1 (e ▸ yy)⟩
  obtain ⟨t,three,distinct,inc,saved⟩ :=
    service l hl live h inH (fun e => gap.1.1 (e.symm ▸ s.center)) useful
  let four := l.erase h
  have fourOK : four.Nodup := (line_cells l hl).2.erase _
  have nf : four.length = 4 := by
    unfold four
    rw [List.length_erase_of_mem inH,(line_cells l hl).1]
  have sub : four ⊆ xs := fun i m =>
    (fill i ((line_cells l hl).2.mem_erase_iff.mp m).2).resolve_left
      ((line_cells l hl).2.mem_erase_iff.mp m).1
  have small : t ⊆ four := fun i m => (line_cells l hl).2.mem_erase_iff.mpr (inc i m).symm
  obtain ⟨q,mq,out⟩ : ∃ q ∈ four, q ∉ t := by
    apply Classical.byContradiction
    intro no
    have short : four.length ≤ t.length := cover_length fourOK
      (fun i m => Classical.byContradiction (fun e => no ⟨i,m,e⟩))
    omega
  have pre := saved.step (fun w => noWin 91 (win_mono (fun _ h => .inr h) w))
    (p := q) ⟨fun m => (List.mem_cons.mp m).elim (fun e => legal.1 (e ▸ sub mq)) out,s.apart q (sub mq)⟩
  have equal : Put (On (91 :: t)) q = On (91 :: four) := by
    rw [put_on]
    refine sameMarks (List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,distinct⟩⟩)
      (by simp [nf,three]) (by
        simp only [List.cons_subset]
        exact ⟨List.mem_cons_of_mem _ mq,List.mem_cons_self,fun _ m => List.mem_cons_of_mem _ (small m)⟩)
    · exact fun m => (List.mem_cons.mp m).elim (fun e => legal.1 (e ▸ sub mq)) out
    · exact fun m => legal.1 (sub (small m))
  rw [equal] at pre
  have now : Gap (On (91 :: four)) base h := by
    refine ⟨⟨fun m => (List.mem_cons.mp m).elim (fun e => legal.2 (.inl e.symm))
      (fun v => gap.1.1 (sub v)),gap.1.2⟩,l,hl,?_⟩
    intro i hi
    by_cases eq : i = h
    · exact .inl eq
    exact .inr (List.mem_cons_of_mem _ ((line_cells l hl).2.mem_erase_iff.mpr ⟨eq,hi⟩))
  have cont := forced now (fun q _ => noWin q) pre.2
  obtain ⟨z,mz,out⟩ : ∃ z ∈ xs, z ∉ four := by
    apply Classical.byContradiction
    intro no
    have short : xs.length ≤ four.length := cover_length s.distinct
      (fun i m => Classical.byContradiction (fun e => no ⟨i,m,e⟩))
    omega
  have free : Free (On (91 :: four)) (Put base h) z :=
    ⟨fun m => (List.mem_cons.mp m).elim (fun e => legal.1 (e ▸ mz)) out,
      fun m => m.elim (fun e => gap.1.1 (e ▸ mz)) (s.apart z mz)⟩
  have ans := (cont.step (noWin h) free).2
  have fin : Put (On (91 :: four)) z = On (91 :: xs) := by
    rw [put_on]
    refine sameMarks (List.nodup_cons.mpr ⟨free.1,List.nodup_cons.mpr ⟨fun e => legal.1 (sub e),fourOK⟩⟩)
      (by simp [nf,len]) (by
        simp only [List.cons_subset]
        exact ⟨List.mem_cons_of_mem _ mz,List.mem_cons_self,fun _ m => List.mem_cons_of_mem _ (sub m)⟩)
  rwa [fin] at ans

def Pair (x y : Cell) := Done [x,y,62] ∧ LineUse x y

theorem next {x y : Cell} (main : Main) (plan : Pair x y)
    (nd : [91,x,y,62].Nodup) : Continue base [x,y,62] := by
  refine Strategy.toContinue (t := 91)
    ⟨final,by unfold base pieces On; decide,nd,rfl,plan.1,?_⟩ main
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  intro xs s n held h g free
  exact delay plan.2 nd.2.1.2 nd.2.2.1 s n held g free

end Cube5.CenterPushN

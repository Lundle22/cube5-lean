import Cube5.CenterPushNormal
import Lean

namespace Cube5.NormalDirect
open CenterTriangle CenterTriangle.Sharp AxisNext Delay Book CenterPushN

/-- These are exact X6 positions, with the fifth O mark after the comma. -/
def cases42 : List (List Cell × Cell) := [
  ([1,6,11,16,62],21),
  ([1,6,11,21,62],16),
  ([1,6,16,21,62],11),
  ([1,11,16,21,62],6),
  ([2,7,12,17,62],22),
  ([2,7,12,22,62],17),
  ([2,7,17,22,62],12),
  ([2,12,17,22,62],7),
  ([3,8,13,18,62],23),
  ([3,8,13,23,62],18),
  ([3,8,18,23,62],13),
  ([3,13,18,23,62],8),
  ([5,6,7,8,62],9),
  ([5,31,57,62,83],109),
  ([5,31,57,62,109],83),
  ([5,31,62,83,109],57),
  ([6,11,16,21,62],1),
  ([6,31,56,62,81],106),
  ([6,31,56,62,106],81),
  ([6,31,62,81,106],56),
  ([6,56,62,81,106],31),
  ([7,12,17,22,62],2),
  ([7,32,57,62,82],107),
  ([7,32,57,62,107],82),
  ([7,32,62,82,107],57),
  ([7,57,62,82,107],32),
  ([11,36,61,62,86],111),
  ([11,36,61,62,111],86),
  ([11,36,62,86,111],61),
  ([11,61,62,86,111],36),
  ([15,41,62,67,93],119),
  ([15,41,62,67,119],93),
  ([15,41,62,93,119],67),
  ([20,40,60,62,80],100),
  ([20,40,60,62,100],80),
  ([20,40,62,80,100],60),
  ([20,45,62,70,120],95),
  ([20,45,62,95,120],70),
  ([20,62,70,95,120],45),
  ([31,36,41,46,62],26),
  ([32,37,42,47,62],27),
  ([36,61,62,86,111],11)]

structure Jobs : Prop where
  seats : ∀ x y, chosen x y = true → Done [x,y,62]
  other : ∀ c ∈ cases42, Answer (On (91 :: c.1)) (On (c.2 :: pieces))

/- Reuse checked certificates inside the original opening modules. This elaborator
    only resolves a private declaration name. The kernel checks its type at every use. -/
open Lean Lean.Elab Lean.Elab.Term in
elab "reuseSeat% " moduleName:ident theoremName:ident : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore moduleName.getId theoremName.getId)

theorem seat (jobs : Jobs) {x y : Cell} (a : allowed x y = true) : Done [x,y,62] := by
  rcases Bool.or_eq_true_iff.mp a with h | h
  · exact jobs.seats x y h
  obtain ⟨t,ht,eq⟩ := List.any_eq_true.mp h
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true eq
  have k := (reuseSeat% Cube5.CenterPushNSeats Cube5.CenterPushN.flips) _ ht
  exact moveDone (jobs.seats _ _ k.1) _ k.2

def Forward (l : List Cell) (h : Cell) : Prop :=
  Answer (On (91 :: 62 :: l.erase h)) (On (h :: pieces))

def Service (x y : Cell) : Prop :=
  ∀ l ∈ lines, (∀ i ∈ l, ¬ goal i) → ∀ h ∈ l, h ≠ 62 →
    (62 ∈ l ∨ (x ∈ l ∧ y ∈ l ∧ x ≠ h ∧ y ≠ h)) →
    (62 ∉ l ∧ Forward l h) ∨
    ∃ t : List Cell, t.length = 3 ∧ t.Nodup ∧
      (∀ i ∈ t, i ∈ l ∧ i ≠ h) ∧ Done t

private theorem final : Put base 91 = goal :=
  reuseSeat% Cube5.CenterPushNCore Cube5.CenterPushN.final

private theorem noWin (p : Cell) : ¬ Win (Put base p) :=
  (reuseSeat% Cube5.CenterPushNCore Cube5.CenterPushN.noWin) p

private theorem delay {x y : Cell} (service : Service x y) (nx : x ≠ 62) (ny : y ≠ 62)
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
  let four := l.erase h
  have fourOK : four.Nodup := (line_cells l hl).2.erase _
  have nf : four.length = 4 := by
    unfold four
    rw [List.length_erase_of_mem inH,(line_cells l hl).1]
  have sub : four ⊆ xs := fun i m =>
    (fill i ((line_cells l hl).2.mem_erase_iff.mp m).2).resolve_left
      ((line_cells l hl).2.mem_erase_iff.mp m).1
  rcases service l hl live h inH (fun e => gap.1.1 (e.symm ▸ s.center)) useful with
    ⟨off,answer⟩ | ⟨t,three,distinct,inc,saved⟩
  · have same : On (62 :: four) = On xs := by
      apply sameMarks (us := 62 :: four) (vs := xs) (List.nodup_cons.mpr ⟨fun m => off (List.mem_of_mem_erase m),fourOK⟩)
      · simp [nf,len]
      exact List.cons_subset.mpr ⟨s.center,sub⟩
    unfold Forward at answer
    change Answer (On (91 :: 62 :: four)) (On (h :: pieces)) at answer
    rw [← put_on,same,put_on] at answer
    unfold base
    rw [put_on]
    exact answer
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


theorem proceed {x y : Cell} (main : Main) (first : Done [x,y,62]) (service : Service x y)
    (nd : [91,x,y,62].Nodup) : Continue base [x,y,62] := by
  refine Strategy.toContinue (t := 91)
    ⟨final,by unfold base pieces On; decide,nd,rfl,first,?_⟩ main
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  intro xs s n held h g free
  exact delay service nd.2.1.2 nd.2.2.1 s n held g free

end Cube5.NormalDirect
#print axioms Cube5.NormalDirect.proceed
#print axioms Cube5.NormalDirect.seat

import Cube5.Narrow
import Cube5.NetworkRow1_3
import Cube5.NetworkRow15_111
import Cube5.NetworkF1Proof
import Cube5.NetworkFXProof
import Cube5.NetworkSpan
import Cube5.SPushFix
import Cube5.CenterPushRemaining

noncomputable section
namespace Cube5.Joint
open Delay CenterTriangle Sharp.Seat Network

def early : List Plan := F1.allPlans ++ FX.allPlans

theorem passed : Proven early := Network.join F1.allValid FX.allValid

def First (xs : List Cell) :=
  ∃ x y r : Cell, ((x = 1 ∧ y = 3) ∨ (x = 15 ∧ y = 111)) ∧
    Free (On (y :: x :: base)) (On (41 :: before)) r ∧
    On (r :: y :: x :: base) = On (xs ++ base)

theorem firstAnswer {xs : List Cell} (hit : First xs) :
    Answer (On (xs ++ base)) (On (41 :: before)) := by
  obtain ⟨x,y,r,choice,legal,same⟩ := hit
  have yes : Safe (On (y :: x :: base)) (On (41 :: before)) := by
    rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Pairs.Row1_3.solved
    exact Pairs.Row15_111.solved
  have calm : Quiet (On (41 :: before)) (On []) := Certificate.protected_quiet (by decide +kernel)
  have clear : ¬ Win (On (41 :: before)) :=
    fun w => calm 62 ⟨by unfold On; decide,by simp [On]⟩ (win_mono (fun _ h => .inr h) w)
  rw [← same, ← put_on]
  exact (yes.step clear legal).2

def Branch (plans : List Plan) : Prop :=
  ∀ xs, Narrow.Needed plans xs → ¬ First xs →
    Answer (On (xs ++ base)) (On (41 :: before))

theorem rest {ps : List Plan} (given : Branch ps) : Narrow.Rest ps := by
  intro xs demand
  by_cases h : First xs
  · exact firstAnswer h
  exact given _ demand h

theorem draw (main : Orbit.Reduced thin goal) (normal : CenterPushN.Jobs)
    (special : Branch early) (one : SPushFix.Pending) : ∀ p, DrawAt p :=
  Narrow.draw passed main normal (rest special) (SPushFix.previous one)

def Remaining (ps : List Plan) (es : List Span.Entry) : Prop :=
  ∀ xs, Narrow.Needed ps xs → ¬ First xs →
    (∃ u, Free (On (xs ++ base)) (On Span.defense) u ∧
      Span.Missing es (Put (On (xs ++ base)) u)) →
    Answer (On (xs ++ base)) (On (41 :: before))

theorem bridge {ps : List Plan} {es : List Span.Entry}
    (grid : Span.Cover Span.space es) (special : Remaining ps es) : Branch ps := by
  intro xs demand no
  by_cases h : ∃ u, Free (On (xs ++ base)) (On Span.defense) u ∧
      Span.Missing es (Put (On (xs ++ base)) u)
  · exact special _ demand no h
  obtain ⟨len,nd,apart,inc,calm,out,_⟩ := demand
  have avail : Free (On (xs ++ base)) (On (41 :: before)) 112 :=
    ⟨fun hit => (List.mem_append.mp hit).elim out (by decide),by unfold On; decide⟩
  refine .inr ⟨112,avail,?_⟩
  rw [put_on]
  apply Pairs.step (by simp [len,base,before])
  intro u hu
  have included : u :: xs ⊆ Span.space := by
    intro i hi
    apply List.mem_filter.mpr
    refine ⟨in_board _,decide_eq_true ?_⟩
    rcases List.mem_cons.mp hi with rfl|mem
    · exact ⟨fun m => hu.1 (List.mem_append_right _ m),hu.2⟩
    have sep := (List.pairwise_append.mp nd).2.2
    refine ⟨fun b => sep i mem i b rfl,?_⟩
    intro m
    exact apart i (List.mem_append_left _ mem) ((List.mem_cons.mp m).resolve_left
      (fun e => out (e ▸ mem)))
  have nodup : (u :: xs).Nodup := List.nodup_cons.mpr
    ⟨fun m => hu.1 (List.mem_append_left _ m),(List.pairwise_append.mp nd).1⟩
  obtain ⟨i,hi,s⟩ := inc.1
  have result := grid (u :: xs) included (by simp [len]) nodup
    ⟨i,List.mem_cons_of_mem _ hi,s⟩
  exact result.resolve_right (fun hole => h ⟨u,hu,by rw [put_on]; exact hole⟩)

end Cube5.Joint
#print axioms Cube5.Joint.draw
#print axioms Cube5.Joint.bridge
#check Cube5.Joint.draw

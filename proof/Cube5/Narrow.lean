import Cube5.Checkpoint
import Cube5.EAttackB
import Cube5.EAttackC
import Cube5.SPushNet

namespace Cube5.Narrow
open Delay CenterTriangle Sharp.Seat

def Miss (plans : List Network.Plan) (a : Marks) :=
  ¬ QuadMask.Equipped a ∧
  ¬ ∃ ds, On (ds ++ base) = a ∧ Network.Covers plans ds

def Needed (plans : List Network.Plan) (xs : List Cell) :=
  xs.length = 3 ∧ (xs ++ base).Nodup ∧ (∀ i ∈ xs ++ base, i ∉ 41 :: before) ∧
  cover 41 xs ∧ Quiet (On (xs ++ base)) (On (41 :: before)) ∧ 112 ∉ xs ∧
  ¬ QuadMask.Finished (On (xs ++ base)) ∧ ¬ QuadMask.Match xs ∧
  ∃ u, Free (On (xs ++ base)) (On (112 :: 41 :: before)) u ∧
    Miss plans (Put (On (xs ++ base)) u)

/-- Preserve the order of play. A missing seventh reply requires us to
    supply a complete sixth decision, including any alternative to 112. -/
def Rest (plans : List Network.Plan) : Prop :=
  ∀ xs, Needed plans xs → Answer (On (xs ++ base)) (On (41 :: before))

theorem allCovered {plans : List Network.Plan} (proof : Network.Proven plans)
    {a : Marks} (calm : Quiet a (On (41 :: before)))
    (leg : Free a (On (41 :: before)) 112)
    (all : ¬ ∃ u, Free a (On (112 :: 41 :: before)) u ∧ Miss plans (Put a u)) :
    Answer a (On (41 :: before)) := by
  refine .inr ⟨112,leg,?_⟩
  rw [put_on]
  refine Safe.of_step (fun w => calm 112 leg (win_mono (fun _ h => .inr h) w)) (.inr ?_)
  intro u free
  have prior : Free a (On (41 :: before)) u :=
    ⟨free.1,fun h => free.2 (List.mem_cons_of_mem 112 h)⟩
  refine ⟨calm _ prior,?_⟩
  by_cases first : QuadMask.Equipped (Put a u)
  · exact QuadMask.equip first
  obtain ⟨ds,eq,keep⟩ : ∃ ds, On (ds ++ base) = Put a u ∧ Network.Covers plans ds :=
    Classical.byContradiction (fun no => all ⟨u,free,first,no⟩)
  rw [← eq]
  exact Network.provide proof keep

theorem ordinary {plans : List Network.Plan} (proof : Network.Proven plans)
    (rest : Rest plans) : EAttack.C.Rest := by
  intro xs n nd apart chosen calm out
  by_cases done : QuadMask.Finished (On (xs ++ base))
  · exact QuadMask.answered done
  by_cases yes : QuadMask.Match xs
  · exact QuadMask.play n out yes
  by_cases hole : ∃ u, Free (On (xs ++ base)) (On (112 :: 41 :: before)) u ∧
      Miss plans (Put (On (xs ++ base)) u)
  · exact rest _ ⟨n,nd,apart,chosen,calm,out,done,yes,hole⟩
  exact allCovered proof calm
    ⟨fun m => (List.mem_append.mp m).elim out (by decide),by unfold On before; decide⟩ hole

theorem anchors {plans : List Network.Plan} (proof : Network.Proven plans) (rest : Rest plans) :
    Sharp.Anchor :=
  Sharp.Seat.remaining (EAttack.reduce (EAttack.B.reduce
    (EAttack.C.reduce (ordinary proof rest))))

theorem draw {plans : List Network.Plan} (proof : Network.Proven plans)
    (main : Orbit.Reduced thin goal)
    (normal : CenterPushN.Jobs) (special : Rest plans) (one : SPushNet.Pending) :
    ∀ p, DrawAt p :=
  draw_of_branches
    (CenterPushN.center (full main) normal (anchors proof special) Sharp.lateChecked)
    (Progress.noncenter (SPushNet.single one))

end Cube5.Narrow

#print axioms Cube5.Narrow.draw

import Cube5.TwinForced

namespace Cube5.Twin.Second

def fifth : List Cell := [50,83,100,91,0]
def sixth : List Cell := [62,64,72,56,68,74]
def forcedX : List Cell := [25,56,62,64,68,72,74]
def forcingO : List Cell := [0,50,75,83,91,100]

theorem force25 (finish : Delay.Answer (On forcedX) (On forcingO)) :
    Defend (On sixth) (On fifth) := by
  have hand : Put (On fifth) 75 = On forcingO := by
    funext p
    simp [Put, On, fifth, forcingO, or_comm, or_assoc, or_left_comm]
  have after : Put (On sixth) 25 = On forcedX := by
    funext p
    simp [Put, On, sixth, forcedX, or_comm, or_assoc, or_left_comm]
  refine ⟨75, by unfold Free On fifth sixth; decide +kernel, ?_⟩
  rw [hand]
  have quiet : Quiet (On sixth) (On forcingO) :=
    Certificate.protected_quiet (by decide +kernel)
  apply (Counter.forced (h := 25) quiet ?_ ?_ ?_).mpr
  · rw [after]; exact finish
  · unfold Win On; decide +kernel
  · unfold Free On; decide +kernel
  · unfold Win Put On; decide +kernel

def survivor : Cell × List Cell := (50, [56,68,74])

def Remainder : Prop :=
  ∀ r ∈ rows, r ≠ Twin.survivor → r ≠ survivor →
    Request (On (fixed ++ r.2)) (Put MainFour r.1) r.2.length

theorem reduce_delayed (finish : Delay.Answer (On forcedX) (On forcingO))
    (next : Remainder) : Twin.Remainder := by
  intro r mem first
  by_cases eq : r = survivor
  · subst r
    refine ⟨fun wrong => ?_, fun _ => ?_⟩
    · simp [survivor] at wrong
    · change Defend (On sixth) (Put (On [83,100,91,0]) 50)
      rw [put_on]
      exact force25 finish
  · exact next _ mem first eq

theorem remaining_count :
    (rows.filter (fun r => r != Twin.survivor && r != survivor)).length = 22 ∧
    rows.Nodup ∧ Twin.survivor ∈ rows ∧ survivor ∈ rows := by
  decide +kernel

end Cube5.Twin.Second

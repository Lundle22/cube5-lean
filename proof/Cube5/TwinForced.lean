import Cube5.Remaining

namespace Cube5.Twin

def fifth : List Cell := [87,83,100,91,0]
def sixth : List Cell := [62,64,72,12,37,112]
def forcedX : List Cell := [12,37,62,64,72,95,112]
def forcingO : List Cell := [0,79,83,87,91,100]

theorem force95 (finish : Delay.Answer (On forcedX) (On forcingO)) :
    Defend (On sixth) (On fifth) := by
  have hand : Put (On fifth) 79 = On forcingO := by
    funext p
    simp [Put, On, fifth, forcingO, or_comm, or_assoc, or_left_comm]
  have after : Put (On sixth) 95 = On forcedX := by
    funext p
    simp [Put, On, sixth, forcedX, or_comm, or_assoc, or_left_comm]
  refine ⟨79, by unfold Free On fifth sixth; decide +kernel, ?_⟩
  rw [hand]
  have quiet : Quiet (On sixth) (On forcingO) :=
    Certificate.protected_quiet (by decide +kernel)
  apply (Counter.forced (h := 95) quiet ?_ ?_ ?_).mpr
  · rw [after]; exact finish
  · unfold Win On; decide +kernel
  · unfold Free On; decide +kernel
  · unfold Win Put On; decide +kernel

def survivor : Cell × List Cell := (87, [12,37,112])

def Remainder : Prop :=
  ∀ r ∈ rows, r ≠ survivor →
    Request (On (fixed ++ r.2)) (Put MainFour r.1) r.2.length

theorem reduce_delayed (finish : Delay.Answer (On forcedX) (On forcingO))
    (next : Remainder) : Delayed := by
  intro r mem
  by_cases eq : r = survivor
  · subst r
    refine ⟨fun wrong => ?_, fun _ => ?_⟩
    · simp [survivor] at wrong
    · change Defend (On sixth) (Put (On [83,100,91,0]) 87)
      rw [put_on]
      exact force95 finish
  · exact next _ mem eq

end Cube5.Twin

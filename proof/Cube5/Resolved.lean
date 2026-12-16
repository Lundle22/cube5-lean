import Cube5.Late0
import Cube5.Late1
import Cube5.Late2
import Cube5.Late3
import Cube5.Late4
import Cube5.Late5
import Cube5.Late6
import Cube5.Late7
import Cube5.Late8
import Cube5.Late9
import Cube5.Late10
import Cube5.Remaining
import Cube5.Reverse

namespace Cube5.Late

def parents : List (List Cell × List Cell) := [
  ([22,32,62,72,82,107,112], [0,33,64,83,91,100]),
  ([22,62,72,82,87,107,112], [0,33,64,83,91,100]),
  ([12,17,22,42,62,72,92], [0,41,64,83,91,100]),
  ([12,17,22,62,72,87,92], [0,41,64,83,91,100]),
  ([12,17,22,42,62,72,122], [0,41,64,83,91,100]),
  ([12,17,22,62,72,87,122], [0,41,64,83,91,100]),
  ([17,22,42,62,72,92,122], [0,41,64,83,91,100]),
  ([17,22,62,72,87,92,122], [0,41,64,83,91,100]),
  ([12,17,22,62,72,92,122], [0,41,64,83,91,100]),
  ([12,22,62,72,87,92,122], [0,41,64,83,91,100]),
  ([12,22,42,62,72,92,122], [0,41,64,83,91,100])]

theorem checked : CheckedBook parents := by
  intro entry h
  simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact intervention0
  · exact intervention1
  · exact intervention2
  · exact intervention3
  · exact intervention4
  · exact intervention5
  · exact intervention6
  · exact intervention7
  · exact intervention8
  · exact intervention9
  · exact intervention10

theorem exceptions : Reverse.Checked :=
  ⟨intervention3, intervention5, intervention8, intervention9, intervention7,
    intervention2, intervention4, intervention10, intervention6, intervention1, intervention0⟩

theorem remaining_draw (openCases : Outstanding parents) : ∀ p, DrawAt p :=
  draw_with_book checked openCases

end Cube5.Late

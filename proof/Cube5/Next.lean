import Cube5.HingeCases
import Cube5.Final
import Cube5.TwinPool
import Cube5.AxisNextOutside
import Cube5.Answers0
import Cube5.Answers1
import Cube5.Answers3
import Cube5.Answers4
import Cube5.Answers5
import Cube5.Answers8
import Cube5.Answers9
import Cube5.Answers10
import Cube5.Answers11
import Cube5.Answers12
import Cube5.Answers13
import Cube5.Answers14
import Cube5.Answers15
import Cube5.Answers16
import Cube5.Answers17
import Cube5.Answers18
import Cube5.Answers20
import Cube5.Answers21
import Cube5.Answers22
import Cube5.Answers23

namespace Cube5.Next

open Twin AxisNext

def proved : List (Cell × List Cell) := [
  (87,[12,37,112]),
  (50,[56,68,74]),
  (12,[37,87,112]),
  (37,[12,87,112]),
  (14,[39,89,114]),
  (39,[14,89,114]),
  (89,[14,39,114]),
  (2,[32,92,122]),
  (32,[2,92,122]),
  (82,[22,42,102]),
  (14,[38,86,110]),
  (54,[59,69,74]),
  (59,[54,69,74]),
  (74,[54,59,69]),
  (4,[34,94,124]),
  (34,[4,94,124]),
  (84,[24,44,104]),
  (24,[44,84,104]),
  (56,[50,68,74]),
  (74,[50,56,68]),
  (54,[58,66,70]),
  (58,[54,66,70])]

def left : List (Cell × List Cell) := rows.filter (fun r => !(proved.contains r))

theorem accounting :
    rows.Nodup ∧ proved.Nodup ∧ proved ⊆ rows ∧ proved.length = 22 ∧
    left.length = 2 := by
  decide +kernel

def Holds (r : Cell × List Cell) : Prop :=
  Request (On (fixed ++ r.2)) (Put MainFour r.1) r.2.length

private theorem cast_request {p : Cell} {rest : List Cell}
    (n : rest.length = 3) {os : List Cell}
    (same : Put MainFour p = On os) (answer : Defend (On (fixed ++ rest)) (On os)) :
    Holds (p, rest) := by
  refine ⟨fun impossible => ?_, fun _ => ?_⟩
  · change rest.length = 2 at impossible
    omega
  · change Defend (On (fixed ++ rest)) (Put MainFour p)
    rw [same]
    exact answer

theorem direct (r : Cell × List Cell) (entry : r ∈ proved) : Holds r := by
  simp only [proved, List.mem_cons, List.not_mem_nil, or_false] at entry
  rcases entry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cast_request rfl (put_on [83,100,91,0] 87) Late.delayed87
  · exact cast_request rfl (put_on [83,100,91,0] 50) Late.delayed50
  · refine cast_request rfl ?_ TwinTables.ready0
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready1
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready3
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready4
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready5
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready8
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready9
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready10
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready11
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready12
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready13
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready14
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready15
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready16
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready17
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready18
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready20
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready21
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready22
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]
  · refine cast_request rfl ?_ TwinTables.ready23
    funext j
    simp [MainFour, Put, On, or_comm, or_assoc, or_left_comm]

theorem complete_delayed (given : ∀ r ∈ left, Holds r) : Delayed := by
  intro r mem
  by_cases checked : r ∈ proved
  · exact direct r checked
  exact given r (List.mem_filter.mpr ⟨mem, by simp [checked]⟩)

/-- Flexible O5 replies with the certified exceptions removed. -/
theorem draw_of_rest (main : QuietFive) (both : TwinQuiet)
    (delayed : ∀ r ∈ left, Holds r)
    (alt : QuietFour) (outer : OutsideFour) : ∀ p, DrawAt p :=
  draw_of_remaining ⟨five main, twins_of_cases both (complete_delayed delayed),
    four alt, Outside.asEnterCases (outside_cases outer)⟩

/-- A second sufficient route needs only quiet handoffs, at the price of
    restricting O5 to three cells in the Twin branch. -/
theorem draw_of_quiet_starts (main : QuietFive) (both : PoolQuiet)
    (alt : QuietFour) (outer : OutsideFour) : ∀ p, DrawAt p :=
  draw_of_quiet main both alt (outside_cases outer)


theorem recover_earlier (plan : Hinge.Plan) :
    ∀ r ∈ left, Holds r := by
  have rem : ∀ r ∈ left, r = (52,[57,67]) ∨ r = (57,[52,67]) := by
    decide +kernel
  intro r member
  rcases rem r member with rfl | rfl
  · exact ⟨fun _ => Hinge.first plan, fun bad => by contradiction⟩
  · exact ⟨fun _ => Hinge.second plan, fun bad => by contradiction⟩


/-- New small conditional interface. Only the positions containing 57
    need to avoid the two missing cells in the Twin opening. -/
theorem draw_of_open (main : QuietFive) (both : Hinge.Careful)
    (alt : QuietFour) (outer : OutsideFour) : ∀ p, DrawAt p :=
  draw_of_rest main (Hinge.quiet_of_careful both)
    (recover_earlier (Hinge.plan_of_careful both)) alt outer

end Cube5.Next

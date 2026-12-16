import Cube5.NormalDirectCore
import Cube5.NDRoute0
import Cube5.NDRoute1
import Cube5.NDRoute2
import Cube5.NDRoute3
import Cube5.NDRoute4
import Cube5.NDRoute5
import Cube5.NDRoute6
import Cube5.NDRoute7
import Cube5.NDRoute8
import Cube5.NDRoute9
import Cube5.NDRoute10
import Cube5.NDRoute11
import Cube5.NDRoute12
import Cube5.NDRoute13
import Cube5.NDRoute14
import Cube5.NDRoute15
import Cube5.NDRoute16
import Cube5.NDRoute17
import Cube5.NDRoute18
import Cube5.NDRoute19
import Cube5.NDRoute20
import Cube5.NDRoute21
import Cube5.NDRoute22
import Cube5.NDRoute23
import Cube5.NDRoute24
import Cube5.NDRoute25
import Cube5.NDRoute26
import Cube5.NDRoute27
import Cube5.NDRoute28
import Cube5.NDRoute29
import Cube5.NDRoute30
import Cube5.NDRoute31
import Cube5.NDRoute32
import Cube5.NDRoute33
import Cube5.NDRoute34
import Cube5.NDRoute35
import Cube5.NDRoute36
import Cube5.NDRoute37
import Cube5.NDRoute38
import Cube5.NDRoute39
import Cube5.NDRoute40
import Cube5.NDRoute41
namespace Cube5.NormalBatch
open NormalDirect Delay CenterPushN
set_option maxRecDepth 30000
set_option maxHeartbeats 90000000
theorem extras : ∀ c ∈ cases42, Answer (On (91 :: c.1)) (On (c.2 :: pieces)) := by
  intro c h
  rcases List.mem_cons.mp h with rfl | h
  · exact route0
  rcases List.mem_cons.mp h with rfl | h
  · exact route1
  rcases List.mem_cons.mp h with rfl | h
  · exact route2
  rcases List.mem_cons.mp h with rfl | h
  · exact route3
  rcases List.mem_cons.mp h with rfl | h
  · exact route4
  rcases List.mem_cons.mp h with rfl | h
  · exact route5
  rcases List.mem_cons.mp h with rfl | h
  · exact route6
  rcases List.mem_cons.mp h with rfl | h
  · exact route7
  rcases List.mem_cons.mp h with rfl | h
  · exact route8
  rcases List.mem_cons.mp h with rfl | h
  · exact route9
  rcases List.mem_cons.mp h with rfl | h
  · exact route10
  rcases List.mem_cons.mp h with rfl | h
  · exact route11
  rcases List.mem_cons.mp h with rfl | h
  · exact route12
  rcases List.mem_cons.mp h with rfl | h
  · exact route13
  rcases List.mem_cons.mp h with rfl | h
  · exact route14
  rcases List.mem_cons.mp h with rfl | h
  · exact route15
  rcases List.mem_cons.mp h with rfl | h
  · exact route16
  rcases List.mem_cons.mp h with rfl | h
  · exact route17
  rcases List.mem_cons.mp h with rfl | h
  · exact route18
  rcases List.mem_cons.mp h with rfl | h
  · exact route19
  rcases List.mem_cons.mp h with rfl | h
  · exact route20
  rcases List.mem_cons.mp h with rfl | h
  · exact route21
  rcases List.mem_cons.mp h with rfl | h
  · exact route22
  rcases List.mem_cons.mp h with rfl | h
  · exact route23
  rcases List.mem_cons.mp h with rfl | h
  · exact route24
  rcases List.mem_cons.mp h with rfl | h
  · exact route25
  rcases List.mem_cons.mp h with rfl | h
  · exact route26
  rcases List.mem_cons.mp h with rfl | h
  · exact route27
  rcases List.mem_cons.mp h with rfl | h
  · exact route28
  rcases List.mem_cons.mp h with rfl | h
  · exact route29
  rcases List.mem_cons.mp h with rfl | h
  · exact route30
  rcases List.mem_cons.mp h with rfl | h
  · exact route31
  rcases List.mem_cons.mp h with rfl | h
  · exact route32
  rcases List.mem_cons.mp h with rfl | h
  · exact route33
  rcases List.mem_cons.mp h with rfl | h
  · exact route34
  rcases List.mem_cons.mp h with rfl | h
  · exact route35
  rcases List.mem_cons.mp h with rfl | h
  · exact route36
  rcases List.mem_cons.mp h with rfl | h
  · exact route37
  rcases List.mem_cons.mp h with rfl | h
  · exact route38
  rcases List.mem_cons.mp h with rfl | h
  · exact route39
  rcases List.mem_cons.mp h with rfl | h
  · exact route40
  rcases List.mem_cons.mp h with rfl | h
  · exact route41
  contradiction
end Cube5.NormalBatch
#print axioms Cube5.NormalBatch.extras

import Cube5.MixedList
import Cube5.PickAxis

namespace Cube5.PickAxis
open MixedOrbit Mixed

set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

def book : List Route := [
  ((1,4),[[],[.flipX],[.flipX,.swapXY],[.flipX,.inner],[.flipX,.swapXY,.swapYZ],[.flipX,.swapXY,.inner],[.flipX,.swapXY,.swapYZ,.inner]]),
  ((2,4),[[],[.flipX],[.flipX,.swapXY],[.flipX,.swapXY,.swapYZ]]),
  ((4,24),[[.flipX],[.flipX,.swapXY],[.flipX,.swapYZ]]),
  ((4,8),[[.flipX],[.flipX,.swapYZ],[.flipX,.inner],[.flipX,.swapYZ,.swapXY],[.flipX,.swapYZ,.inner],[.flipX,.swapYZ,.swapXY,.layers],[.flipX,.swapYZ,.swapXY,.inner],[.flipY,.swapYZ,.swapXY,.inner,.layers]]),
  ((4,11),[[.flipX],[.swapXY],[.flipX,.swapXY],[.flipX,.swapYZ],[.flipX,.inner],[.flipY,.swapXY],[.flipX,.swapXY,.swapYZ],[.flipX,.swapXY,.inner],[.flipX,.swapYZ,.swapXY],[.flipX,.swapYZ,.inner],[.swapXY,.swapYZ,.layers],[.flipX,.flipY,.swapXY,.inner],[.flipX,.swapXY,.swapYZ,.swapXY],[.flipX,.swapXY,.swapYZ,.inner],[.flipX,.swapYZ,.swapXY,.inner],[.flipY,.swapXY,.swapYZ,.layers],[.flipX,.swapXY,.swapYZ,.swapXY,.inner],[.flipX,.swapXY,.swapYZ,.inner,.layers],[.flipZ,.swapXY,.swapYZ,.layers,.inner]]),
  ((8,24),[[.flipX,.flipY],[.flipX,.flipY,.swapXY],[.flipX,.flipY,.swapYZ],[.flipX,.flipY,.swapXY,.swapYZ],[.flipX,.flipY,.swapYZ,.swapXY],[.flipX,.swapYZ,.swapXY,.layers],[.flipX,.flipY,.swapXY,.swapYZ,.swapXY],[.flipX,.swapXY,.swapYZ,.swapXY,.layers]]),
  ((6,33),[[.flipX,.layers],[.flipX,.swapXY,.layers],[.flipX,.swapYZ,.layers],[.flipX,.layers,.inner],[.swapYZ,.swapXY,.layers],[.flipX,.swapXY,.swapYZ,.layers],[.flipX,.swapXY,.layers,.inner],[.flipX,.swapYZ,.swapXY,.layers],[.flipX,.swapYZ,.layers,.inner],[.swapXY,.swapYZ,.swapXY,.layers],[.flipX,.swapXY,.swapYZ,.swapXY,.layers],[.flipX,.swapXY,.swapYZ,.layers,.inner],[.flipX,.swapYZ,.swapXY,.layers,.inner],[.flipZ,.swapYZ,.swapXY,.layers,.inner],[.flipX,.swapXY,.swapYZ,.swapXY,.layers,.inner],[.flipZ,.swapXY,.swapYZ,.swapXY,.layers,.inner]]),
  ((12,24),[[],[.flipX],[.flipY],[.flipX,.flipY],[.flipX,.flipY,.swapYZ],[.flipX,.flipY,.swapYZ,.swapXY]]),
  ((2,20),[[],[.flipX],[.flipY],[.swapYZ],[.flipX,.swapYZ],[.flipY,.swapXY],[.flipY,.swapYZ],[.flipY,.swapXY,.swapYZ],[.flipY,.swapYZ,.swapXY],[.flipY,.swapXY,.swapYZ,.swapXY]]),
  ((24,104),[[.flipX,.flipY],[.flipX,.flipY,.swapXY],[.flipX,.flipY,.swapXY,.swapYZ]]),
  ((24,43),[[.flipX,.flipY],[.flipX,.flipY,.inner]]),
  ((4,32),[[.flipX],[.layers],[.flipX,.swapXY],[.flipX,.layers],[.flipX,.inner],[.layers,.inner],[.flipX,.swapXY,.swapYZ],[.flipX,.swapXY,.inner],[.flipX,.layers,.inner],[.flipX,.swapXY,.swapYZ,.inner]]),
  ((24,33),[[.flipX,.flipY],[.flipX,.flipY,.swapXY],[.flipX,.flipY,.swapYZ],[.flipX,.flipY,.inner],[.flipX,.flipY,.swapXY,.inner],[.flipX,.flipY,.swapYZ,.inner]]),
  ((4,30),[[.flipX],[.layers],[.flipX,.swapXY],[.flipX,.inner],[.flipX,.swapXY,.swapYZ],[.flipX,.swapXY,.inner],[.flipX,.layers,.inner],[.flipX,.swapXY,.swapYZ,.inner]]),
  ((12,33),[[],[.flipX],[.flipY],[.swapXY],[.inner],[.flipX,.layers],[.flipX,.inner],[.flipY,.inner],[.swapXY,.inner],[.flipX,.swapYZ,.layers],[.flipX,.layers,.inner],[.flipX,.swapYZ,.swapXY,.layers],[.flipX,.swapYZ,.layers,.inner],[.flipX,.swapYZ,.swapXY,.layers,.inner]]),
  ((24,58),[[.flipX,.flipY],[.flipX,.flipY,.swapXY],[.flipX,.flipY,.swapYZ],[.flipX,.flipY,.swapXY,.swapYZ],[.flipX,.flipY,.swapYZ,.swapXY],[.flipX,.swapYZ,.swapXY,.layers],[.flipX,.flipY,.swapXY,.swapYZ,.swapXY],[.flipX,.flipZ,.swapYZ,.swapXY,.layers],[.flipX,.swapXY,.swapYZ,.swapXY,.layers],[.flipX,.swapYZ,.swapXY,.layers,.inner]]),
  ((4,47),[[.flipX],[.flipX,.swapXY],[.flipX,.swapYZ],[.flipX,.inner],[.flipY,.swapYZ],[.flipY,.layers],[.layers,.inner],[.flipX,.flipY,.swapYZ],[.flipX,.flipY,.layers],[.flipX,.swapXY,.swapYZ],[.flipX,.swapXY,.inner],[.flipX,.swapYZ,.swapXY],[.flipX,.swapYZ,.inner],[.flipX,.layers,.inner],[.flipX,.swapXY,.swapYZ,.swapXY],[.flipX,.swapXY,.swapYZ,.inner],[.flipX,.swapYZ,.swapXY,.inner],[.flipY,.flipZ,.swapYZ,.inner],[.swapYZ,.layers,.inner,.layers],[.flipX,.swapXY,.swapYZ,.swapXY,.inner]]),
  ((24,108),[[.flipX,.flipY],[.flipX,.flipY,.swapXY],[.flipX,.flipY,.swapYZ],[.flipX,.flipY,.swapXY,.swapYZ],[.flipX,.flipY,.swapYZ,.swapXY],[.flipX,.flipY,.swapXY,.swapYZ,.swapXY],[.flipX,.flipZ,.swapYZ,.swapXY,.layers],[.flipX,.swapYZ,.swapXY,.layers,.inner]]),
  ((6,43),[[.flipX,.flipY,.layers],[.flipZ,.inner,.layers],[.swapYZ,.swapXY,.layers],[.flipX,.flipY,.swapYZ,.layers],[.flipZ,.swapYZ,.inner,.layers],[.flipX,.flipY,.swapYZ,.swapXY,.layers],[.flipZ,.swapYZ,.swapXY,.layers,.inner],[.flipZ,.swapYZ,.swapXY,.inner,.layers]]),
  ((4,60),[[.flipX],[.flipX,.swapXY],[.swapXY,.swapYZ],[.flipX,.swapXY,.swapYZ],[.flipY,.swapXY,.swapYZ],[.flipZ,.swapXY,.swapYZ],[.flipY,.flipZ,.swapXY,.swapYZ]]),
  ((4,70),[[.flipX],[.flipX,.swapYZ],[.flipX,.swapYZ,.swapXY],[.flipY,.swapYZ,.swapXY],[.flipY,.flipZ,.swapYZ,.swapXY]]),
  ((4,120),[[.flipX]]),
  ((8,58),[[.flipX,.swapYZ,.swapXY,.layers],[.flipX,.flipZ,.swapYZ,.swapXY,.layers]]),
  ((1,3),[[]]),
  ((1,19),[[],[.swapYZ],[.flipX,.inner],[.flipX,.swapYZ,.inner]]),
  ((1,16),[[],[.swapYZ],[.flipX,.inner],[.flipX,.swapYZ,.inner]]),
  ((1,7),[[],[.flipX],[.swapYZ],[.flipX,.inner],[.flipY,.inner],[.swapYZ,.layers],[.flipX,.flipY,.inner],[.flipX,.swapYZ,.layers],[.flipX,.swapYZ,.inner],[.flipY,.swapYZ,.inner,.layers],[.flipZ,.swapYZ,.layers,.inner]]),
  ((1,8),[[],[.swapYZ],[.flipX,.inner],[.flipX,.swapYZ,.inner],[.flipX,.swapYZ,.swapXY,.layers],[.flipX,.swapXY,.swapYZ,.swapXY,.layers],[.flipY,.swapYZ,.swapXY,.inner,.layers],[.flipY,.swapXY,.swapYZ,.swapXY,.inner,.layers]]),
  ((1,15),[[],[.swapYZ],[.flipX,.inner],[.flipX,.swapYZ,.inner]]),
  ((1,10),[[],[.swapXY],[.swapYZ],[.flipX,.inner],[.flipY,.swapXY],[.swapXY,.swapYZ],[.swapXY,.inner],[.flipX,.swapYZ,.inner],[.flipY,.swapXY,.swapYZ],[.flipY,.swapXY,.inner],[.swapXY,.swapYZ,.inner],[.flipY,.swapXY,.swapYZ,.inner]]),
  ((1,11),[[],[.swapXY],[.swapYZ],[.flipY,.swapXY],[.swapXY,.swapYZ,.layers],[.flipY,.swapXY,.swapYZ,.layers]]),
  ((1,12),[[],[.flipX],[.flipY],[.swapXY],[.swapYZ],[.flipX,.flipY],[.flipX,.swapXY],[.flipY,.swapXY],[.flipX,.flipY,.swapXY]]),
  ((1,13),[[],[.swapYZ],[.flipX,.swapXY],[.flipX,.flipY,.swapXY],[.flipX,.swapXY,.swapYZ,.layers],[.flipX,.flipY,.swapXY,.swapYZ,.layers]]),
  ((1,21),[[],[.swapYZ]]),
  ((1,22),[[],[.flipY],[.swapYZ],[.flipX,.flipY],[.flipY,.swapYZ],[.flipX,.flipY,.swapYZ]]),
  ((1,23),[[],[.swapYZ]]),
  ((1,30),[[],[.flipX,.inner]]),
  ((1,32),[[],[.layers],[.flipX,.layers],[.flipX,.inner],[.layers,.inner],[.flipX,.layers,.inner]]),
  ((1,90),[[],[.flipX,.inner]]),
  ((1,35),[[],[.swapYZ],[.flipX,.inner],[.swapXY,.swapYZ],[.swapXY,.layers],[.flipX,.swapYZ,.inner],[.flipY,.swapXY,.swapYZ],[.flipY,.swapXY,.layers],[.flipX,.swapXY,.layers,.inner],[.flipZ,.swapXY,.swapYZ,.inner],[.flipZ,.swapXY,.inner,.layers],[.flipY,.flipZ,.swapXY,.swapYZ,.inner]]),
  ((1,66),[[],[.swapYZ],[.flipX,.inner],[.flipX,.swapYZ,.inner],[.flipY,.swapYZ,.swapXY,.layers],[.flipX,.swapYZ,.swapXY,.inner,.layers],[.flipY,.flipZ,.swapYZ,.swapXY,.layers],[.flipY,.swapXY,.swapYZ,.swapXY,.layers],[.flipY,.swapYZ,.swapXY,.layers,.inner],[.flipX,.swapXY,.swapYZ,.swapXY,.inner,.layers],[.flipY,.flipZ,.swapXY,.swapYZ,.swapXY,.layers],[.flipY,.swapXY,.swapYZ,.swapXY,.layers,.inner]]),
  ((1,67),[[],[.swapYZ],[.flipX,.inner],[.flipX,.swapYZ,.inner],[.flipY,.swapYZ,.layers],[.swapYZ,.inner,.layers],[.flipX,.flipY,.swapYZ,.layers],[.flipX,.swapYZ,.inner,.layers],[.flipY,.flipZ,.swapYZ,.layers],[.flipY,.swapYZ,.swapXY,.layers],[.flipY,.swapYZ,.layers,.inner],[.flipZ,.swapYZ,.inner,.layers],[.swapYZ,.swapXY,.inner,.layers],[.swapYZ,.inner,.layers,.inner],[.flipX,.flipY,.swapYZ,.swapXY,.layers],[.flipX,.swapYZ,.swapXY,.inner,.layers],[.flipY,.flipZ,.swapYZ,.swapXY,.layers],[.flipY,.swapYZ,.swapXY,.layers,.inner],[.flipZ,.swapYZ,.swapXY,.inner,.layers],[.swapYZ,.swapXY,.inner,.layers,.inner]]),
  ((1,38),[[],[.swapYZ],[.flipX,.inner],[.flipX,.swapXY,.layers],[.flipX,.swapYZ,.inner],[.flipX,.flipY,.swapXY,.layers],[.flipX,.swapXY,.swapYZ,.layers],[.flipX,.swapXY,.layers,.inner],[.flipZ,.swapXY,.inner,.layers],[.flipX,.flipY,.swapXY,.swapYZ,.layers],[.flipX,.swapXY,.swapYZ,.layers,.inner],[.flipZ,.swapXY,.swapYZ,.inner,.layers]]),
  ((1,65),[[],[.swapYZ],[.flipX,.inner],[.flipX,.swapYZ,.inner],[.flipY,.swapXY,.swapYZ,.swapXY],[.flipY,.swapYZ,.swapXY,.layers],[.swapXY,.swapYZ,.swapXY,.inner],[.swapYZ,.swapXY,.inner,.layers],[.flipY,.flipZ,.swapXY,.swapYZ,.swapXY],[.flipY,.flipZ,.swapYZ,.swapXY,.layers],[.flipZ,.swapXY,.swapYZ,.swapXY,.inner],[.flipZ,.swapYZ,.swapXY,.inner,.layers]]),
  ((6,79),[[.swapYZ,.swapXY,.layers],[.flipX,.swapYZ,.swapXY,.inner],[.swapXY,.swapYZ,.swapXY,.layers],[.flipX,.swapXY,.swapYZ,.swapXY,.inner]]),
  ((2,40),[[],[.flipX],[.swapYZ],[.flipX,.swapYZ],[.flipY,.layers],[.flipY,.swapYZ,.layers]]),
  ((1,45),[[],[.swapYZ],[.flipX,.inner],[.flipX,.swapYZ,.inner]]),
  ((1,47),[[],[.swapYZ],[.flipX,.inner],[.flipY,.swapYZ],[.flipY,.layers],[.layers,.inner],[.flipX,.flipY,.swapYZ],[.flipX,.flipY,.layers],[.flipX,.swapYZ,.inner],[.flipX,.layers,.inner],[.flipY,.flipZ,.swapYZ,.inner],[.swapYZ,.layers,.inner,.layers]]),
  ((1,48),[[],[.swapYZ],[.flipX,.inner],[.flipX,.swapYZ,.inner]]),
  ((6,78),[[.swapXY,.inner,.layers],[.flipX,.flipZ,.swapXY,.layers],[.swapXY,.swapYZ,.swapXY,.layers],[.flipX,.flipZ,.swapXY,.swapYZ,.layers]]),
  ((1,60),[[],[.flipX,.inner],[.swapXY,.swapYZ],[.flipY,.swapXY,.swapYZ],[.flipZ,.swapXY,.swapYZ],[.swapXY,.swapYZ,.inner],[.flipY,.flipZ,.swapXY,.swapYZ],[.flipY,.swapXY,.swapYZ,.inner],[.flipZ,.swapXY,.swapYZ,.inner],[.flipY,.flipZ,.swapXY,.swapYZ,.inner]]),
  ((8,12),[[],[.flipX],[.flipY],[.swapXY],[.flipX,.swapYZ,.swapXY,.layers]]),
  ((12,108),[[],[.flipX],[.flipY],[.swapXY],[.flipX,.flipZ,.swapYZ,.swapXY,.layers]]),
  ((1,70),[[],[.swapYZ],[.flipX,.inner],[.flipX,.swapYZ,.inner],[.flipY,.swapYZ,.swapXY],[.flipY,.flipZ,.swapYZ,.swapXY],[.flipY,.swapXY,.swapYZ,.swapXY],[.flipY,.swapYZ,.swapXY,.inner],[.flipY,.flipZ,.swapXY,.swapYZ,.swapXY],[.flipY,.flipZ,.swapYZ,.swapXY,.inner],[.flipY,.swapXY,.swapYZ,.swapXY,.inner],[.flipY,.flipZ,.swapXY,.swapYZ,.swapXY,.inner]]),
  ((1,71),[[],[.swapYZ],[.flipY,.swapYZ,.swapXY],[.flipY,.flipZ,.swapYZ,.swapXY],[.flipY,.swapXY,.swapYZ,.swapXY,.layers],[.swapXY,.swapYZ,.swapXY,.layers,.inner]]),
  ((1,72),[[],[.swapYZ],[.flipY,.swapYZ],[.flipX,.flipY,.swapYZ],[.flipY,.flipZ,.swapYZ],[.flipY,.swapYZ,.swapXY],[.flipX,.flipY,.flipZ,.swapYZ],[.flipX,.flipY,.swapYZ,.swapXY],[.flipY,.flipZ,.swapYZ,.swapXY],[.flipX,.flipY,.flipZ,.swapYZ,.swapXY]]),
  ((1,73),[[],[.swapYZ],[.flipX,.flipY,.swapYZ,.swapXY],[.flipX,.flipY,.flipZ,.swapYZ,.swapXY],[.flipX,.flipY,.swapXY,.swapYZ,.swapXY,.layers],[.flipX,.swapXY,.swapYZ,.swapXY,.layers,.inner]]),
  ((6,18),[[.swapYZ,.swapXY,.layers]]),
  ((8,66),[[.flipX,.swapYZ,.swapXY,.layers],[.flipY,.swapYZ,.swapXY,.layers],[.flipY,.flipZ,.swapYZ,.swapXY,.layers]]),
  ((8,116),[[.flipX,.swapYZ,.swapXY,.layers]]),
  ((2,7),[[],[.swapYZ],[.inner],[.flipY,.inner],[.swapYZ,.layers],[.swapYZ,.inner],[.flipY,.swapYZ,.inner,.layers]]),
  ((2,10),[[],[.flipX],[.swapYZ],[.flipX,.swapYZ]]),
  ((2,11),[[],[.flipX],[.swapXY],[.swapYZ],[.flipX,.swapYZ],[.flipY,.swapXY],[.swapXY,.swapYZ,.layers],[.flipY,.swapXY,.swapYZ,.layers]]),
  ((2,12),[[],[.flipY],[.swapXY],[.swapYZ],[.flipY,.swapXY]]),
  ((2,22),[[],[.swapYZ]]),
  ((2,32),[[],[.inner]]),
  ((2,35),[[],[.flipX],[.swapYZ],[.inner],[.flipX,.swapYZ],[.flipX,.inner],[.swapXY,.swapYZ],[.swapXY,.layers],[.swapYZ,.inner],[.flipX,.swapYZ,.inner],[.flipY,.swapXY,.swapYZ],[.flipY,.swapXY,.layers],[.flipX,.swapXY,.layers,.inner],[.flipZ,.swapXY,.swapYZ,.inner],[.flipZ,.swapXY,.inner,.layers],[.flipY,.flipZ,.swapXY,.swapYZ,.inner]]),
  ((2,36),[[],[.flipX],[.swapYZ],[.inner],[.flipX,.swapYZ],[.flipX,.inner],[.swapYZ,.inner],[.flipX,.swapYZ,.inner]]),
  ((2,37),[[],[.swapYZ],[.layers],[.inner],[.flipY,.layers],[.swapXY,.layers],[.swapYZ,.inner],[.layers,.inner],[.flipY,.swapXY,.layers],[.flipY,.layers,.inner],[.swapXY,.layers,.inner],[.flipY,.swapXY,.layers,.inner]]),
  ((2,42),[[],[.swapYZ]]),
  ((2,47),[[],[.swapYZ],[.inner],[.flipY,.swapYZ],[.flipY,.layers],[.swapYZ,.inner],[.layers,.inner],[.flipY,.flipZ,.swapYZ,.inner]]),
  ((2,60),[[],[.flipX],[.swapXY,.swapYZ],[.flipY,.swapXY,.swapYZ],[.flipZ,.swapXY,.swapYZ],[.flipY,.flipZ,.swapXY,.swapYZ]]),
  ((12,58),[[],[.flipX],[.flipY],[.swapXY],[.flipX,.swapYZ,.swapXY,.layers],[.flipX,.flipZ,.swapYZ,.swapXY,.layers]]),
  ((2,70),[[],[.flipX],[.swapYZ],[.flipX,.swapYZ]]),
  ((2,71),[[],[.flipX],[.swapYZ],[.flipX,.swapYZ],[.flipY,.swapYZ,.swapXY],[.flipY,.flipZ,.swapYZ,.swapXY],[.flipY,.swapXY,.swapYZ,.swapXY,.layers],[.swapXY,.swapYZ,.swapXY,.layers,.inner]]),
  ((2,72),[[],[.swapYZ],[.flipY,.swapYZ],[.flipY,.flipZ,.swapYZ],[.flipY,.swapYZ,.swapXY],[.flipY,.flipZ,.swapYZ,.swapXY]]),
  ((2,122),[[]]),
  ((7,13),[[],[.flipX],[.swapYZ,.layers],[.flipX,.swapYZ,.layers]]),
  ((7,12),[[],[.flipY],[.swapXY],[.flipY,.swapXY],[.swapYZ,.layers]]),
  ((7,17),[[],[.swapYZ,.layers]]),
  ((7,27),[[],[.flipY,.inner]]),
  ((7,35),[[],[.flipX],[.flipY,.inner],[.swapXY,.swapYZ],[.flipX,.flipY,.inner],[.flipX,.swapYZ,.layers],[.flipY,.swapYZ,.inner,.layers],[.flipZ,.swapXY,.swapYZ,.inner]]),
  ((7,37),[[],[.layers],[.flipY,.layers],[.flipY,.inner],[.swapXY,.layers],[.swapYZ,.layers],[.layers,.inner],[.flipY,.swapXY,.layers],[.flipY,.layers,.inner],[.swapXY,.layers,.inner],[.flipY,.swapXY,.layers,.inner],[.flipY,.swapYZ,.inner,.layers]]),
  ((7,77),[[],[.flipY,.inner]]),
  ((7,60),[[],[.flipX],[.swapXY,.swapYZ],[.swapYZ,.layers],[.flipX,.swapYZ,.layers],[.flipY,.swapXY,.swapYZ],[.flipZ,.swapXY,.swapYZ],[.swapXY,.swapYZ,.swapXY],[.flipY,.flipZ,.swapXY,.swapYZ],[.flipY,.swapXY,.swapYZ,.swapXY],[.flipZ,.swapXY,.swapYZ,.swapXY],[.flipY,.flipZ,.swapXY,.swapYZ,.swapXY]]),
  ((7,65),[[],[.flipX],[.swapYZ,.layers],[.flipX,.swapYZ,.layers]]),
  ((12,107),[[],[.flipY],[.flipZ],[.swapXY],[.flipY,.swapXY],[.flipZ,.swapYZ,.layers]]),
  ((7,117),[[]]),
  ((12,37),[[],[.inner]]),
  ((12,52),[[],[.flipY],[.swapXY],[.flipY,.swapXY]]),
  ((12,57),[[],[.flipY],[.swapXY],[.flipY,.swapXY]]),
  ((12,112),[[]])
]

def proved : List Pair := [(1,3),(1,4),(1,7),(1,8),(1,10),(5,7),(6,57),(1,13),(3,5),(6,9),(1,19),(4,5),(5,9),(1,22),(5,19),(1,30),(1,32),(4,30),(3,30),(1,35),(1,38),(19,26),(9,25),(1,47),(19,30),(6,90),(6,37),(5,77),(1,66),(30,72),(1,70),(25,47),(1,72),(1,73),(1,90),(24,25),(25,49),(2,4),(2,7),(2,10),(7,10),(32,37),(10,17),(3,10),(10,13),(4,10),(2,22),(2,32),(4,32),(2,35),(2,36),(2,37),(8,50),(10,38),(2,47),(36,57),(36,107),(32,72),(10,92),(2,70),(10,107),(2,72),(10,117),(32,122),(2,97),(2,122),(3,4),(3,8),(3,9),(3,11),(3,12),(3,13),(3,16),(3,17),(3,21),(3,22),(3,23),(3,35),(3,37),(3,38),(3,60),(3,65),(3,66),(3,70),(3,71),(3,72),(3,73),(3,90),(3,92),(3,95),(3,96),(3,97),(4,8),(4,11),(4,13),(4,16),(4,24),(4,37),(4,43),(4,47),(41,57),(4,70),(4,90),(43,100),(4,92),(4,97),(4,120),(4,121),(7,12),(35,47),(27,47),(7,27),(7,35),(7,37),(27,107),(35,57),(47,51),(7,117),(9,57),(9,83),(9,78),(9,14),(29,70),(45,79),(37,47),(37,43),(12,37),(37,57),(37,71),(12,57),(14,57),(37,72),(37,104),(37,112),(17,57),(19,57),(12,112),(37,97),(71,107),(47,107),(72,107),(17,107),(43,54),(83,90),(43,79),(83,104),(43,104),(24,104)]
def needs : List Request := [

]

theorem allStarts : complete book = true := by decide +kernel
theorem hasMoves : book.all (canPlay (spread (proved ++ needs.map Prod.fst))) = true := by
  decide +kernel
theorem subset : proved ⊆ selected := by decide +kernel
theorem partialRows : needs.all (matchesRows directMasks exceptionMasks) = true := by
  decide +kernel
theorem counts : book.length = 92 ∧ proved.length = 148 ∧
    needs.length = 0 ∧ (needs.map (fun r => r.2.2.length)).sum = 0 := by
  decide +kernel

theorem noncenter (one : Defenses.SingleRest) (rest : Supply needs) : OutsideDefense := by
  apply PickAxis.outside allStarts hasMoves one
  intro e entry
  rcases List.mem_append.mp entry with good | needed
  · exact completePart e (subset good)
  exact closeRows (pairs := needs.map Prod.fst) general extra rfl partialRows rest e needed

theorem draw (main : Turn.Main) (both : Defenses.Both) (alt : Defenses.Alternate)
    (one : Defenses.SingleRest) (rest : Supply needs) : ∀ p, DrawAt p :=
  draw_of_branches (Defenses.center main both alt) (noncenter one rest)

end Cube5.PickAxis

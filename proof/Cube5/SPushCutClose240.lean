import Cube5.SPushCutFront240x
import Cube5.SPushCutResults
import Cube5.SPushDeepSetBoard013
import Cube5.SPushDeepSetBoard022
import Cube5.SPushDeepSetBoard024
import Cube5.SPushDeepSetBoard035
import Cube5.SPushFarBoard000
import Cube5.SPushFarBoard001
import Cube5.SPushFarBoard008
import Cube5.SPushFarBoard010

noncomputable section
namespace Cube5.SPushCut.Close240
set_option maxHeartbeats 90000000
set_option maxRecDepth 45000

theorem ready240 : Front240x240.Needs := trivial
theorem ready251 : Front240x251.Needs := trivial
theorem ready260 : Front240x260.Needs := trivial
theorem ready268 : Front240x268.Needs := (restrict (seed (x:=13) (y:=88) (r:=38) (u:=113) SPushDeepSet.done304 s9 (by decide +kernel)) (by decide +kernel))
theorem ready279 : Front240x279.Needs := trivial
theorem ready291 : Front240x291.Needs := trivial
theorem ready307 : Front240x307.Needs := (restrict (merge (seed (x:=8) (y:=9) (r:=5) (u:=6) SPushDeepSet.done106 s0 (by decide +kernel)) (merge (seed (x:=8) (y:=9) (r:=5) (u:=7) SPushFar.done450 s0 (by decide +kernel)) (seed (x:=8) (y:=9) (r:=6) (u:=7) SPushFar.done214 s0 (by decide +kernel)))) (by decide +kernel))
theorem ready322 : Front240x322.Needs := (restrict (seed (x:=7) (y:=8) (r:=5) (u:=6) SPushDeepSet.done192 s0 (by decide +kernel)) (by decide +kernel))
theorem ready343 : Front240x343.Needs := (restrict (merge (seed (x:=7) (y:=107) (r:=32) (u:=57) SPushDeepSet.done178 s9 (by decide +kernel)) (merge (seed (x:=7) (y:=107) (r:=32) (u:=82) SPushFar.done504 s9 (by decide +kernel)) (seed (x:=7) (y:=107) (r:=57) (u:=82) SPushFar.done250 s9 (by decide +kernel)))) (by decide +kernel))
theorem chain : Removes Front240x240.m240 Front240x343.m360 := Front240x.reduce ⟨⟨⟨ready240,ready251⟩,⟨ready260,ready268⟩⟩,⟨⟨ready279,ready291⟩,⟨ready307,⟨ready322,ready343⟩⟩⟩⟩

end Cube5.SPushCut.Close240
#print axioms Cube5.SPushCut.Close240.chain

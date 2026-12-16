import Cube5.SPushCutFront020x
import Cube5.SPushCutResults
import Cube5.SPushDeepSetBoard003
import Cube5.SPushDeepSetBoard007
import Cube5.SPushDeepSetBoard010
import Cube5.SPushDeepSetBoard013
import Cube5.SPushDeepSetBoard042
import Cube5.SPushDeepSetBoard047
import Cube5.SPushDeepSetBoard048
import Cube5.SPushDeepSetBoard049
import Cube5.SPushDeepSetBoard052
import Cube5.SPushFarBoard000
import Cube5.SPushFarBoard001
import Cube5.SPushFarBoard003
import Cube5.SPushFarBoard006
import Cube5.SPushFarBoard007
import Cube5.SPushFarBoard008
import Cube5.SPushFarBoard009

noncomputable section
namespace Cube5.SPushCut.Close020
set_option maxHeartbeats 90000000
set_option maxRecDepth 45000

theorem ready20 : Front020x020.Needs := trivial
theorem ready21 : Front020x021.Needs := (restrict (merge (merge (seed (x:=8) (y:=23) (r:=3) (u:=13) SPushFar.done413 s4 (by decide +kernel)) (seed (x:=8) (y:=23) (r:=3) (u:=18) SPushFar.done417 s4 (by decide +kernel))) (merge (seed (x:=8) (y:=23) (r:=4) (u:=41) SPushDeepSet.done473 s4 (by decide +kernel)) (seed (x:=8) (y:=23) (r:=13) (u:=18) SPushFar.done314 s4 (by decide +kernel)))) (by decide +kernel))
theorem ready22 : Front020x022.Needs := (restrict (seed (x:=8) (y:=60) (r:=83) (u:=87) SPushDeepSet.done61 s8 (by decide +kernel)) (by decide +kernel))
theorem ready23 : Front020x023.Needs := (restrict (seed (x:=13) (y:=23) (r:=3) (u:=18) SPushDeepSet.done31 s4 (by decide +kernel)) (by decide +kernel))
theorem ready24 : Front020x024.Needs := (restrict (merge (seed (x:=14) (y:=67) (r:=33) (u:=43) SPushDeepSet.done393 s4 (by decide +kernel)) (seed (x:=14) (y:=67) (r:=81) (u:=91) SPushDeepSet.done393 s7 (by decide +kernel))) (by decide +kernel))
theorem ready25 : Front020x025.Needs := trivial
theorem ready26 : Front020x026.Needs := (restrict (seed (x:=13) (y:=103) (r:=19) (u:=43) SPushFar.done224 s2 (by decide +kernel)) (by decide +kernel))
theorem ready27 : Front020x027.Needs := trivial
theorem ready28 : Front020x028.Needs := (restrict (merge (merge (merge (seed (x:=33) (y:=43) (r:=18) (u:=68) SPushDeepSet.done510 s0 (by decide +kernel)) (seed (x:=33) (y:=43) (r:=18) (u:=118) SPushFar.done392 s9 (by decide +kernel))) (merge (seed (x:=33) (y:=43) (r:=19) (u:=83) SPushFar.done437 s0 (by decide +kernel)) (merge (seed (x:=33) (y:=43) (r:=28) (u:=38) SPushDeepSet.done446 s0 (by decide +kernel)) (seed (x:=33) (y:=43) (r:=28) (u:=48) SPushFar.done467 s5 (by decide +kernel))))) (merge (merge (seed (x:=33) (y:=43) (r:=38) (u:=48) SPushDeepSet.done446 s1 (by decide +kernel)) (merge (seed (x:=33) (y:=43) (r:=68) (u:=118) SPushDeepSet.done510 s1 (by decide +kernel)) (seed (x:=33) (y:=43) (r:=79) (u:=83) SPushFar.done437 s2 (by decide +kernel)))) (merge (seed (x:=33) (y:=43) (r:=83) (u:=92) SPushFar.done453 s11 (by decide +kernel)) (merge (seed (x:=33) (y:=43) (r:=83) (u:=95) SPushFar.done437 s3 (by decide +kernel)) (seed (x:=33) (y:=43) (r:=83) (u:=115) SPushFar.done437 s1 (by decide +kernel)))))) (by decide +kernel))
theorem ready29 : Front020x029.Needs := (restrict (seed (x:=3) (y:=8) (r:=13) (u:=18) SPushDeepSet.done105 s0 (by decide +kernel)) (by decide +kernel))
theorem ready30 : Front020x030.Needs := trivial
theorem ready31 : Front020x031.Needs := (restrict (seed (x:=12) (y:=63) (r:=43) (u:=91) SPushDeepSet.done468 s4 (by decide +kernel)) (by decide +kernel))
theorem ready33 : Front020x033.Needs := (restrict (merge (seed (x:=4) (y:=24) (r:=9) (u:=14) SPushDeepSet.done107 s11 (by decide +kernel)) (merge (seed (x:=4) (y:=24) (r:=20) (u:=100) SPushDeepSet.done83 s4 (by decide +kernel)) (seed (x:=4) (y:=24) (r:=104) (u:=120) SPushDeepSet.done83 s11 (by decide +kernel)))) (by decide +kernel))
theorem ready34 : Front020x034.Needs := trivial
theorem ready35 : Front020x035.Needs := (restrict (merge (seed (x:=19) (y:=115) (r:=15) (u:=119) SPushDeepSet.done455 s9 (by decide +kernel)) (seed (x:=19) (y:=115) (r:=43) (u:=91) SPushFar.done240 s9 (by decide +kernel))) (by decide +kernel))
theorem ready37 : Front020x037.Needs := trivial
theorem ready39 : Front020x039.Needs := trivial
theorem chain : Removes Front020x020.m20 Front020x039.m40 := Front020x.reduce ⟨⟨⟨⟨ready20,ready21⟩,⟨ready22,ready23⟩⟩,⟨⟨ready24,ready25⟩,⟨ready26,ready27⟩⟩⟩,⟨⟨⟨ready28,ready29⟩,⟨ready30,ready31⟩⟩,⟨⟨ready33,ready34⟩,⟨ready35,⟨ready37,ready39⟩⟩⟩⟩⟩

end Cube5.SPushCut.Close020
#print axioms Cube5.SPushCut.Close020.chain

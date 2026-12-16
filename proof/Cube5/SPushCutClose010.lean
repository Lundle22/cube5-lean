import Cube5.SPushCutFront010x
import Cube5.SPushCutResults
import Cube5.SPushDeepSetBoard000
import Cube5.SPushDeepSetBoard001
import Cube5.SPushDeepSetBoard002
import Cube5.SPushDeepSetBoard004
import Cube5.SPushDeepSetBoard005
import Cube5.SPushDeepSetBoard006
import Cube5.SPushDeepSetBoard007
import Cube5.SPushDeepSetBoard008
import Cube5.SPushDeepSetBoard010
import Cube5.SPushDeepSetBoard011
import Cube5.SPushDeepSetBoard012
import Cube5.SPushDeepSetBoard013
import Cube5.SPushDeepSetBoard014
import Cube5.SPushDeepSetBoard015
import Cube5.SPushDeepSetBoard017
import Cube5.SPushDeepSetBoard021
import Cube5.SPushDeepSetBoard022
import Cube5.SPushDeepSetBoard023
import Cube5.SPushDeepSetBoard024
import Cube5.SPushDeepSetBoard025
import Cube5.SPushDeepSetBoard030
import Cube5.SPushDeepSetBoard032
import Cube5.SPushDeepSetBoard042
import Cube5.SPushFarBoard005
import Cube5.SPushFarBoard006
import Cube5.SPushFarBoard007
import Cube5.SPushFarBoard008
import Cube5.SPushFarBoard011

noncomputable section
namespace Cube5.SPushCut.Close010
set_option maxHeartbeats 90000000
set_option maxRecDepth 45000

theorem ready10 : Front010x010.Needs := (restrict (merge (seed (x:=4) (y:=19) (r:=9) (u:=14) SPushDeepSet.done1 s0 (by decide +kernel)) (merge (seed (x:=4) (y:=19) (r:=9) (u:=24) SPushFar.done430 s11 (by decide +kernel)) (seed (x:=4) (y:=19) (r:=14) (u:=24) SPushFar.done380 s11 (by decide +kernel)))) (by decide +kernel))
theorem ready11 : Front010x011.Needs := trivial
theorem ready12 : Front010x012.Needs := (restrict (seed (x:=12) (y:=79) (r:=24) (u:=60) SPushDeepSet.done168 s0 (by decide +kernel)) (by decide +kernel))
theorem ready13 : Front010x013.Needs := (restrict (merge (merge (merge (merge (merge (seed (x:=12) (y:=52) (r:=2) (u:=4) SPushDeepSet.done15 s2 (by decide +kernel)) (seed (x:=12) (y:=52) (r:=4) (u:=7) SPushDeepSet.done8 s0 (by decide +kernel))) (merge (seed (x:=12) (y:=52) (r:=4) (u:=21) SPushDeepSet.done38 s0 (by decide +kernel)) (merge (seed (x:=12) (y:=52) (r:=4) (u:=27) SPushDeepSet.done8 s2 (by decide +kernel)) (seed (x:=12) (y:=52) (r:=4) (u:=33) SPushDeepSet.done136 s2 (by decide +kernel))))) (merge (merge (seed (x:=12) (y:=52) (r:=4) (u:=60) SPushDeepSet.done274 s2 (by decide +kernel)) (seed (x:=12) (y:=52) (r:=4) (u:=63) SPushDeepSet.done22 s2 (by decide +kernel))) (merge (seed (x:=12) (y:=52) (r:=4) (u:=72) SPushDeepSet.done98 s4 (by decide +kernel)) (merge (seed (x:=12) (y:=52) (r:=4) (u:=101) SPushDeepSet.done38 s2 (by decide +kernel)) (seed (x:=12) (y:=52) (r:=4) (u:=112) SPushDeepSet.done98 s8 (by decide +kernel)))))) (merge (merge (merge (seed (x:=12) (y:=52) (r:=4) (u:=123) SPushDeepSet.done52 s11 (by decide +kernel)) (seed (x:=12) (y:=52) (r:=18) (u:=60) SPushDeepSet.done114 s4 (by decide +kernel))) (merge (seed (x:=12) (y:=52) (r:=20) (u:=60) SPushDeepSet.done274 s6 (by decide +kernel)) (merge (seed (x:=12) (y:=52) (r:=24) (u:=60) SPushDeepSet.done102 s4 (by decide +kernel)) (seed (x:=12) (y:=52) (r:=33) (u:=40) SPushDeepSet.done125 s0 (by decide +kernel))))) (merge (merge (seed (x:=12) (y:=52) (r:=33) (u:=60) SPushDeepSet.done43 s2 (by decide +kernel)) (seed (x:=12) (y:=52) (r:=33) (u:=80) SPushDeepSet.done125 s2 (by decide +kernel))) (merge (seed (x:=12) (y:=52) (r:=33) (u:=91) SPushDeepSet.done69 s2 (by decide +kernel)) (merge (seed (x:=12) (y:=52) (r:=37) (u:=60) SPushDeepSet.done2 s4 (by decide +kernel)) (seed (x:=12) (y:=52) (r:=40) (u:=80) SPushDeepSet.done180 s10 (by decide +kernel))))))) (merge (merge (merge (merge (seed (x:=12) (y:=52) (r:=41) (u:=60) SPushDeepSet.done43 s6 (by decide +kernel)) (seed (x:=12) (y:=52) (r:=41) (u:=83) SPushDeepSet.done254 s0 (by decide +kernel))) (merge (seed (x:=12) (y:=52) (r:=41) (u:=85) SPushDeepSet.done119 s10 (by decide +kernel)) (merge (seed (x:=12) (y:=52) (r:=43) (u:=60) SPushDeepSet.done90 s4 (by decide +kernel)) (seed (x:=12) (y:=52) (r:=43) (u:=81) SPushDeepSet.done254 s2 (by decide +kernel))))) (merge (merge (seed (x:=12) (y:=52) (r:=43) (u:=87) SPushDeepSet.done59 s2 (by decide +kernel)) (seed (x:=12) (y:=52) (r:=43) (u:=96) SPushDeepSet.done183 s6 (by decide +kernel))) (merge (seed (x:=12) (y:=52) (r:=57) (u:=60) SPushDeepSet.done2 s8 (by decide +kernel)) (merge (seed (x:=12) (y:=52) (r:=60) (u:=61) SPushDeepSet.done2 s10 (by decide +kernel)) (seed (x:=12) (y:=52) (r:=60) (u:=78) SPushDeepSet.done114 s8 (by decide +kernel)))))) (merge (merge (merge (seed (x:=12) (y:=52) (r:=60) (u:=81) SPushDeepSet.done43 s10 (by decide +kernel)) (seed (x:=12) (y:=52) (r:=60) (u:=83) SPushDeepSet.done90 s8 (by decide +kernel))) (merge (seed (x:=12) (y:=52) (r:=60) (u:=90) SPushDeepSet.done114 s10 (by decide +kernel)) (merge (seed (x:=12) (y:=52) (r:=60) (u:=91) SPushDeepSet.done90 s10 (by decide +kernel)) (seed (x:=12) (y:=52) (r:=60) (u:=100) SPushDeepSet.done274 s10 (by decide +kernel))))) (merge (merge (seed (x:=12) (y:=52) (r:=60) (u:=104) SPushDeepSet.done102 s8 (by decide +kernel)) (merge (seed (x:=12) (y:=52) (r:=60) (u:=120) SPushDeepSet.done102 s10 (by decide +kernel)) (seed (x:=12) (y:=52) (r:=64) (u:=94) SPushDeepSet.done195 s2 (by decide +kernel)))) (merge (seed (x:=12) (y:=52) (r:=65) (u:=81) SPushDeepSet.done119 s6 (by decide +kernel)) (merge (seed (x:=12) (y:=52) (r:=67) (u:=83) SPushDeepSet.done59 s0 (by decide +kernel)) (seed (x:=12) (y:=52) (r:=83) (u:=116) SPushDeepSet.done183 s10 (by decide +kernel)))))))) (by decide +kernel))
theorem ready14 : Front010x014.Needs := trivial
theorem ready15 : Front010x015.Needs := (restrict (merge (seed (x:=12) (y:=33) (r:=43) (u:=83) SPushFar.done376 s0 (by decide +kernel)) (merge (seed (x:=12) (y:=33) (r:=67) (u:=91) SPushDeepSet.done6 s6 (by decide +kernel)) (seed (x:=12) (y:=33) (r:=67) (u:=112) SPushDeepSet.done46 s9 (by decide +kernel)))) (by decide +kernel))
theorem ready16 : Front010x016.Needs := (restrict (merge (merge (seed (x:=4) (y:=12) (r:=11) (u:=64) SPushDeepSet.done87 s0 (by decide +kernel)) (seed (x:=4) (y:=12) (r:=20) (u:=100) SPushDeepSet.done191 s4 (by decide +kernel))) (merge (seed (x:=4) (y:=12) (r:=72) (u:=120) SPushDeepSet.done206 s9 (by decide +kernel)) (merge (seed (x:=4) (y:=12) (r:=81) (u:=104) SPushDeepSet.done109 s8 (by decide +kernel)) (seed (x:=4) (y:=12) (r:=112) (u:=120) SPushDeepSet.done201 s9 (by decide +kernel))))) (by decide +kernel))
theorem ready17 : Front010x017.Needs := trivial
theorem ready18 : Front010x018.Needs := (restrict (merge (merge (seed (x:=8) (y:=16) (r:=4) (u:=20) SPushFar.done509 s4 (by decide +kernel)) (seed (x:=8) (y:=16) (r:=4) (u:=22) SPushDeepSet.done395 s0 (by decide +kernel))) (merge (seed (x:=8) (y:=16) (r:=4) (u:=51) SPushFar.done449 s0 (by decide +kernel)) (merge (seed (x:=8) (y:=16) (r:=14) (u:=20) SPushDeepSet.done395 s4 (by decide +kernel)) (seed (x:=8) (y:=16) (r:=20) (u:=55) SPushFar.done449 s4 (by decide +kernel))))) (by decide +kernel))
theorem ready19 : Front010x019.Needs := (restrict (seed (x:=12) (y:=81) (r:=43) (u:=112) SPushDeepSet.done58 s11 (by decide +kernel)) (by decide +kernel))
theorem chain : Removes Front010x010.m10 Front010x019.m20 := Front010x.reduce ⟨⟨⟨ready10,ready11⟩,⟨ready12,⟨ready13,ready14⟩⟩⟩,⟨⟨ready15,ready16⟩,⟨ready17,⟨ready18,ready19⟩⟩⟩⟩

end Cube5.SPushCut.Close010
#print axioms Cube5.SPushCut.Close010.chain

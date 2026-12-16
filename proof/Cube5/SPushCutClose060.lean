import Cube5.SPushCutFront060x
import Cube5.SPushCutResults
import Cube5.SPushDeepSetBoard001
import Cube5.SPushDeepSetBoard042
import Cube5.SPushDeepSetBoard043
import Cube5.SPushDeepSetBoard044
import Cube5.SPushDeepSetBoard045
import Cube5.SPushDeepSetBoard046
import Cube5.SPushDeepSetBoard048
import Cube5.SPushDeepSetBoard051
import Cube5.SPushFarBoard008

noncomputable section
namespace Cube5.SPushCut.Close060
set_option maxHeartbeats 90000000
set_option maxRecDepth 45000

theorem ready60 : Front060x060.Needs := trivial
theorem ready62 : Front060x062.Needs := (restrict (seed (x:=4) (y:=63) (r:=35) (u:=55) SPushDeepSet.done11 s2 (by decide +kernel)) (by decide +kernel))
theorem ready64 : Front060x064.Needs := trivial
theorem ready66 : Front060x066.Needs := trivial
theorem ready68 : Front060x068.Needs := trivial
theorem ready70 : Front060x070.Needs := trivial
theorem ready72 : Front060x072.Needs := (restrict (merge (seed (x:=8) (y:=83) (r:=78) (u:=88) SPushDeepSet.done462 s2 (by decide +kernel)) (merge (seed (x:=8) (y:=83) (r:=78) (u:=98) SPushDeepSet.done427 s4 (by decide +kernel)) (seed (x:=8) (y:=83) (r:=88) (u:=98) SPushDeepSet.done498 s9 (by decide +kernel)))) (by decide +kernel))
theorem ready74 : Front060x074.Needs := trivial
theorem ready76 : Front060x076.Needs := ⟨(restrict (merge (merge (seed (x:=12) (y:=43) (r:=18) (u:=68) SPushDeepSet.done442 s4 (by decide +kernel)) (seed (x:=12) (y:=43) (r:=18) (u:=118) SPushDeepSet.done420 s10 (by decide +kernel))) (merge (seed (x:=12) (y:=43) (r:=68) (u:=118) SPushDeepSet.done388 s7 (by decide +kernel)) (seed (x:=12) (y:=43) (r:=83) (u:=91) SPushFar.done433 s4 (by decide +kernel)))) (by decide +kernel)),(restrict (merge (seed (x:=19) (y:=95) (r:=43) (u:=103) SPushDeepSet.done400 s5 (by decide +kernel)) (merge (seed (x:=19) (y:=95) (r:=83) (u:=103) SPushDeepSet.done400 s8 (by decide +kernel)) (seed (x:=19) (y:=95) (r:=91) (u:=103) SPushDeepSet.done400 s11 (by decide +kernel)))) (by decide +kernel))⟩
theorem ready78 : Front060x078.Needs := trivial
theorem ready81 : Front060x081.Needs := trivial
theorem ready83 : Front060x083.Needs := trivial
theorem ready86 : Front060x086.Needs := trivial
theorem ready88 : Front060x088.Needs := trivial
theorem chain : Removes Front060x060.m60 Front060x088.m90 := Front060x.reduce ⟨⟨⟨ready60,⟨ready62,ready64⟩⟩,⟨⟨ready66,ready68⟩,⟨ready70,ready72⟩⟩⟩,⟨⟨ready74,⟨ready76,ready78⟩⟩,⟨⟨ready81,ready83⟩,⟨ready86,ready88⟩⟩⟩⟩

end Cube5.SPushCut.Close060
#print axioms Cube5.SPushCut.Close060.chain

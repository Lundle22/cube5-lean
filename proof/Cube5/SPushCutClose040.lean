import Cube5.SPushCutFront040x
import Cube5.SPushCutResults
import Cube5.SPushDeepSetBoard002
import Cube5.SPushDeepSetBoard003
import Cube5.SPushDeepSetBoard009
import Cube5.SPushDeepSetBoard012
import Cube5.SPushDeepSetBoard038
import Cube5.SPushDeepSetBoard043
import Cube5.SPushDeepSetBoard051
import Cube5.SPushFarBoard003
import Cube5.SPushFarBoard005

noncomputable section
namespace Cube5.SPushCut.Close040
set_option maxHeartbeats 90000000
set_option maxRecDepth 45000

theorem ready40 : Front040x040.Needs := (restrict (seed (x:=4) (y:=67) (r:=20) (u:=100) SPushDeepSet.done21 s6 (by decide +kernel)) (by decide +kernel))
theorem ready42 : Front040x042.Needs := trivial
theorem ready44 : Front040x044.Needs := (restrict (seed (x:=4) (y:=14) (r:=20) (u:=100) SPushDeepSet.done28 s0 (by decide +kernel)) (by decide +kernel))
theorem ready45 : Front040x045.Needs := (restrict (merge (seed (x:=19) (y:=23) (r:=18) (u:=43) SPushFar.done311 s4 (by decide +kernel)) (seed (x:=19) (y:=23) (r:=43) (u:=68) SPushFar.done364 s4 (by decide +kernel))) (by decide +kernel))
theorem ready47 : Front040x047.Needs := trivial
theorem ready48 : Front040x048.Needs := (restrict (seed (x:=4) (y:=33) (r:=20) (u:=100) SPushDeepSet.done19 s2 (by decide +kernel)) (by decide +kernel))
theorem ready49 : Front040x049.Needs := (restrict (merge (seed (x:=4) (y:=20) (r:=43) (u:=100) SPushDeepSet.done72 s4 (by decide +kernel)) (merge (seed (x:=4) (y:=20) (r:=83) (u:=100) SPushDeepSet.done72 s8 (by decide +kernel)) (seed (x:=4) (y:=20) (r:=91) (u:=100) SPushDeepSet.done72 s10 (by decide +kernel)))) (by decide +kernel))
theorem ready50 : Front040x050.Needs := trivial
theorem ready52 : Front040x052.Needs := trivial
theorem ready54 : Front040x054.Needs := trivial
theorem ready56 : Front040x056.Needs := (restrict (merge (merge (seed (x:=43) (y:=63) (r:=18) (u:=68) SPushDeepSet.done345 s0 (by decide +kernel)) (seed (x:=43) (y:=63) (r:=18) (u:=118) SPushFar.done312 s9 (by decide +kernel))) (merge (seed (x:=43) (y:=63) (r:=65) (u:=81) SPushDeepSet.done96 s4 (by decide +kernel)) (merge (seed (x:=43) (y:=63) (r:=68) (u:=118) SPushDeepSet.done345 s1 (by decide +kernel)) (seed (x:=43) (y:=63) (r:=69) (u:=81) SPushDeepSet.done96 s5 (by decide +kernel))))) (by decide +kernel))
theorem ready58 : Front040x058.Needs := (restrict (merge (seed (x:=43) (y:=87) (r:=18) (u:=68) SPushDeepSet.done497 s4 (by decide +kernel)) (merge (seed (x:=43) (y:=87) (r:=18) (u:=118) SPushDeepSet.done406 s11 (by decide +kernel)) (seed (x:=43) (y:=87) (r:=68) (u:=118) SPushDeepSet.done497 s5 (by decide +kernel)))) (by decide +kernel))
theorem chain : Removes Front040x040.m40 Front040x058.m60 := Front040x.reduce ⟨⟨⟨ready40,⟨ready42,ready44⟩⟩,⟨ready45,⟨ready47,ready48⟩⟩⟩,⟨⟨ready49,⟨ready50,ready52⟩⟩,⟨ready54,⟨ready56,ready58⟩⟩⟩⟩

end Cube5.SPushCut.Close040
#print axioms Cube5.SPushCut.Close040.chain

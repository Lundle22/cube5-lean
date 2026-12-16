import Cube5.SPushCutFront120x
import Cube5.SPushCutResults
import Cube5.SPushDeepSetBoard019
import Cube5.SPushDeepSetBoard040
import Cube5.SPushFarBoard000
import Cube5.SPushFarBoard010

noncomputable section
namespace Cube5.SPushCut.Close120
set_option maxHeartbeats 90000000
set_option maxRecDepth 45000

theorem ready120 : Front120x120.Needs := trivial
theorem ready123 : Front120x123.Needs := trivial
theorem ready129 : Front120x129.Needs := (restrict (seed (x:=12) (y:=14) (r:=10) (u:=11) SPushDeepSet.done369 s0 (by decide +kernel)) (by decide +kernel))
theorem ready132 : Front120x132.Needs := (restrict (merge (seed (x:=13) (y:=63) (r:=38) (u:=88) SPushFar.done232 s2 (by decide +kernel)) (merge (seed (x:=13) (y:=63) (r:=38) (u:=113) SPushDeepSet.done152 s9 (by decide +kernel)) (seed (x:=13) (y:=63) (r:=88) (u:=113) SPushFar.done478 s9 (by decide +kernel)))) (by decide +kernel))
theorem ready137 : Front120x137.Needs := trivial
theorem ready142 : Front120x142.Needs := trivial
theorem ready147 : Front120x147.Needs := trivial
theorem ready152 : Front120x152.Needs := trivial
theorem ready157 : Front120x157.Needs := trivial
theorem ready166 : Front120x166.Needs := trivial
theorem ready173 : Front120x173.Needs := trivial
theorem ready177 : Front120x177.Needs := trivial
theorem chain : Removes Front120x120.m120 Front120x177.m180 := Front120x.reduce ⟨⟨⟨ready120,⟨ready123,ready129⟩⟩,⟨ready132,⟨ready137,ready142⟩⟩⟩,⟨⟨ready147,⟨ready152,ready157⟩⟩,⟨ready166,⟨ready173,ready177⟩⟩⟩⟩

end Cube5.SPushCut.Close120
#print axioms Cube5.SPushCut.Close120.chain

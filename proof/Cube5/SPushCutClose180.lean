import Cube5.SPushCutFront180x
import Cube5.SPushCutResults

noncomputable section
namespace Cube5.SPushCut.Close180
set_option maxHeartbeats 90000000
set_option maxRecDepth 45000

theorem ready180 : Front180x180.Needs := trivial
theorem ready189 : Front180x189.Needs := trivial
theorem ready195 : Front180x195.Needs := trivial
theorem ready201 : Front180x201.Needs := trivial
theorem ready210 : Front180x210.Needs := trivial
theorem ready217 : Front180x217.Needs := trivial
theorem ready225 : Front180x225.Needs := trivial
theorem ready235 : Front180x235.Needs := trivial
theorem chain : Removes Front180x180.m180 Front180x235.m240 := Front180x.reduce ⟨⟨⟨ready180,ready189⟩,⟨ready195,ready201⟩⟩,⟨⟨ready210,ready217⟩,⟨ready225,ready235⟩⟩⟩

end Cube5.SPushCut.Close180
#print axioms Cube5.SPushCut.Close180.chain

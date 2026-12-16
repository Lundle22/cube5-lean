import Cube5.SharpRoute
import Cube5.EAttack_26_31_36_46_62_41
import Cube5.EAttack_5_31_57_62_109_83
import Cube5.EAttack_12_31_37_62_87_112
import Cube5.EAttack_31_37_62_87_112_12
import Cube5.EAttack_10_31_62_88_114_36
import Cube5.EAttack_26_31_41_46_62_36
import Cube5.EAttack_12_31_62_87_112_37
import Cube5.EAttack_25_31_43_49_62_37
import Cube5.EAttack_22_31_62_82_102_42
import Cube5.EAttack_25_31_37_49_62_43
import Cube5.EAttack_26_31_36_41_62_46
import Cube5.EAttack_31_57_62_67_72_52
import Cube5.EAttack_31_58_62_66_70_54
import Cube5.EAttack_6_31_62_81_106_56
import Cube5.EAttack_31_50_62_68_74_56
import Cube5.EAttack_5_31_62_83_109_57
import Cube5.EAttack_31_52_62_67_72_57
import Cube5.EAttack_31_61_62_63_64_60
import Cube5.EAttack_31_60_62_63_64_61
import Cube5.EAttack_31_60_61_62_64_63
import Cube5.EAttack_31_60_61_62_63_64
import Cube5.EAttack_31_52_57_62_72_67
import Cube5.EAttack_31_50_56_62_74_68
import Cube5.EAttack_31_54_58_62_66_70
import Cube5.EAttack_31_52_57_62_67_72
import Cube5.EAttack_6_31_56_62_106_81
import Cube5.EAttack_22_31_42_62_102_82
import Cube5.EAttack_12_31_37_62_112_87
import Cube5.EAttack_10_31_36_62_114_88
import Cube5.EAttack_22_31_42_62_82_102
import Cube5.EAttack_6_31_56_62_81_106
import Cube5.EAttack_5_31_57_62_83_109
import Cube5.EAttack_14_31_38_62_86_110
import Cube5.EAttack_10_31_36_62_88_114
import Cube5.EAttack_2_31_32_62_92_122
import Cube5.EAttack_31_32_62_92_122_2
import Cube5.EAttack_31_57_62_83_109_5
import Cube5.EAttack_31_56_62_81_106_6
import Cube5.EAttack_31_36_62_88_114_10
import Cube5.EAttack_31_38_62_86_110_14
import Cube5.EAttack_31_42_62_82_102_22
import Cube5.EAttack_31_37_43_49_62_25
import Cube5.EAttack_31_36_41_46_62_26
import Cube5.EAttack_2_31_62_92_122_32
import Cube5.EAttack_14_31_62_86_110_38
import Cube5.EAttack_25_31_37_43_62_49
import Cube5.EAttack_31_56_62_68_74_50
import Cube5.EAttack_31_54_62_66_70_58
import Cube5.EAttack_31_54_58_62_70_66
import Cube5.EAttack_31_50_56_62_68_74
import Cube5.EAttack_14_31_38_62_110_86
import Cube5.EAttack_2_31_32_62_122_92

namespace Cube5.CenterTriangle.Sharp

private theorem add {e : List Cell × Cell} {es : List (List Cell × Cell)}
    (solved : Respond e) (rest : ∀ a ∈ es, Respond a) : ∀ a ∈ e :: es, Respond a := by
  intro a m
  rcases List.mem_cons.mp m with rfl | more
  · exact solved
  · exact rest _ more

/-- Unconditional defense of every delayed theft in the exceptional opening. -/
theorem lateChecked : Late := by
  unfold Late blocks
  refine add Cube5.EAttack.direct_26_31_36_46_62_41 ?_
  refine add Cube5.EAttack.direct_5_31_57_62_109_83 ?_
  refine add Cube5.EAttack.direct_12_31_37_62_87_112 ?_
  refine add Cube5.EAttack.direct_31_37_62_87_112_12 ?_
  refine add Cube5.EAttack.direct_10_31_62_88_114_36 ?_
  refine add Cube5.EAttack.direct_26_31_41_46_62_36 ?_
  refine add Cube5.EAttack.direct_12_31_62_87_112_37 ?_
  refine add Cube5.EAttack.direct_25_31_43_49_62_37 ?_
  refine add Cube5.EAttack.direct_22_31_62_82_102_42 ?_
  refine add Cube5.EAttack.direct_25_31_37_49_62_43 ?_
  refine add Cube5.EAttack.direct_26_31_36_41_62_46 ?_
  refine add Cube5.EAttack.direct_31_57_62_67_72_52 ?_
  refine add Cube5.EAttack.direct_31_58_62_66_70_54 ?_
  refine add Cube5.EAttack.direct_6_31_62_81_106_56 ?_
  refine add Cube5.EAttack.direct_31_50_62_68_74_56 ?_
  refine add Cube5.EAttack.direct_5_31_62_83_109_57 ?_
  refine add Cube5.EAttack.direct_31_52_62_67_72_57 ?_
  refine add Cube5.EAttack.direct_31_61_62_63_64_60 ?_
  refine add Cube5.EAttack.direct_31_60_62_63_64_61 ?_
  refine add Cube5.EAttack.direct_31_60_61_62_64_63 ?_
  refine add Cube5.EAttack.direct_31_60_61_62_63_64 ?_
  refine add Cube5.EAttack.direct_31_52_57_62_72_67 ?_
  refine add Cube5.EAttack.direct_31_50_56_62_74_68 ?_
  refine add Cube5.EAttack.direct_31_54_58_62_66_70 ?_
  refine add Cube5.EAttack.direct_31_52_57_62_67_72 ?_
  refine add Cube5.EAttack.direct_6_31_56_62_106_81 ?_
  refine add Cube5.EAttack.direct_22_31_42_62_102_82 ?_
  refine add Cube5.EAttack.direct_12_31_37_62_112_87 ?_
  refine add Cube5.EAttack.direct_10_31_36_62_114_88 ?_
  refine add Cube5.EAttack.direct_22_31_42_62_82_102 ?_
  refine add Cube5.EAttack.direct_6_31_56_62_81_106 ?_
  refine add Cube5.EAttack.direct_5_31_57_62_83_109 ?_
  refine add Cube5.EAttack.direct_14_31_38_62_86_110 ?_
  refine add Cube5.EAttack.direct_10_31_36_62_88_114 ?_
  refine add Cube5.EAttack.direct_2_31_32_62_92_122 ?_
  refine add Cube5.EAttack.direct_31_32_62_92_122_2 ?_
  refine add Cube5.EAttack.direct_31_57_62_83_109_5 ?_
  refine add Cube5.EAttack.direct_31_56_62_81_106_6 ?_
  refine add Cube5.EAttack.direct_31_36_62_88_114_10 ?_
  refine add Cube5.EAttack.direct_31_38_62_86_110_14 ?_
  refine add Cube5.EAttack.direct_31_42_62_82_102_22 ?_
  refine add Cube5.EAttack.direct_31_37_43_49_62_25 ?_
  refine add Cube5.EAttack.direct_31_36_41_46_62_26 ?_
  refine add Cube5.EAttack.direct_2_31_62_92_122_32 ?_
  refine add Cube5.EAttack.direct_14_31_62_86_110_38 ?_
  refine add Cube5.EAttack.direct_25_31_37_43_62_49 ?_
  refine add Cube5.EAttack.direct_31_56_62_68_74_50 ?_
  refine add Cube5.EAttack.direct_31_54_62_66_70_58 ?_
  refine add Cube5.EAttack.direct_31_54_58_62_70_66 ?_
  refine add Cube5.EAttack.direct_31_50_56_62_68_74 ?_
  refine add Cube5.EAttack.direct_14_31_38_62_110_86 ?_
  refine add Cube5.EAttack.direct_2_31_32_62_122_92 ?_
  simp

theorem centerOnly (main : Main) (normalPlan : NormalPlan) (first : Anchor) :
    CenterDefense := centerFrom main normalPlan first lateChecked

end Cube5.CenterTriangle.Sharp

#print axioms Cube5.CenterTriangle.Sharp.lateChecked
#print axioms Cube5.CenterTriangle.Sharp.centerOnly

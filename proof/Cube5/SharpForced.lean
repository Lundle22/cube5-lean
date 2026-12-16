import Cube5.SharpSeat
import Cube5.EAttackForced_41_2_32_92_122
import Cube5.EAttackForced_41_4_29_54_79
import Cube5.EAttackForced_41_5_57_83_109
import Cube5.EAttackForced_41_6_56_81_106
import Cube5.EAttackForced_41_10_36_88_114
import Cube5.EAttackForced_41_12_37_87_112
import Cube5.EAttackForced_41_14_38_86_110
import Cube5.EAttackForced_41_22_42_82_102
import Cube5.EAttackForced_41_25_37_43_49
import Cube5.EAttackForced_41_29_4_54_79
import Cube5.EAttackForced_41_32_2_92_122
import Cube5.EAttackForced_41_36_10_88_114
import Cube5.EAttackForced_41_37_12_87_112
import Cube5.EAttackForced_41_37_25_43_49
import Cube5.EAttackForced_41_38_14_86_110
import Cube5.EAttackForced_41_42_22_82_102
import Cube5.EAttackForced_41_43_25_37_49
import Cube5.EAttackForced_41_49_25_37_43
import Cube5.EAttackForced_41_50_56_68_74
import Cube5.EAttackForced_41_52_57_67_72
import Cube5.EAttackForced_41_54_4_29_79
import Cube5.EAttackForced_41_54_58_66_70
import Cube5.EAttackForced_41_56_6_81_106
import Cube5.EAttackForced_41_56_50_68_74
import Cube5.EAttackForced_41_57_5_83_109
import Cube5.EAttackForced_41_57_52_67_72
import Cube5.EAttackForced_41_58_54_66_70
import Cube5.EAttackForced_41_60_61_63_64
import Cube5.EAttackForced_41_61_60_63_64
import Cube5.EAttackForced_41_63_60_61_64
import Cube5.EAttackForced_41_64_60_61_63
import Cube5.EAttackForced_41_66_54_58_70
import Cube5.EAttackForced_41_67_52_57_72
import Cube5.EAttackForced_41_68_50_56_74
import Cube5.EAttackForced_41_70_54_58_66
import Cube5.EAttackForced_41_72_52_57_67
import Cube5.EAttackForced_41_74_50_56_68
import Cube5.EAttackForced_41_79_4_29_54
import Cube5.EAttackForced_41_81_6_56_106
import Cube5.EAttackForced_41_82_22_42_102
import Cube5.EAttackForced_41_83_5_57_109
import Cube5.EAttackForced_41_86_14_38_110
import Cube5.EAttackForced_41_87_12_37_112
import Cube5.EAttackForced_41_88_10_36_114
import Cube5.EAttackForced_41_92_2_32_122
import Cube5.EAttackForced_41_100_101_102_103
import Cube5.EAttackForced_41_101_100_102_103
import Cube5.EAttackForced_41_102_22_42_82
import Cube5.EAttackForced_41_102_100_101_103
import Cube5.EAttackForced_41_103_100_101_102
import Cube5.EAttackForced_41_106_6_56_81
import Cube5.EAttackForced_41_109_5_57_83
import Cube5.EAttackForced_41_109_114_119_124
import Cube5.EAttackForced_41_110_14_38_86
import Cube5.EAttackForced_41_112_12_37_87
import Cube5.EAttackForced_41_114_10_36_88
import Cube5.EAttackForced_41_114_109_119_124
import Cube5.EAttackForced_41_119_109_114_124
import Cube5.EAttackForced_41_122_2_32_92
import Cube5.EAttackForced_83_26_36_41_46
import Cube5.EAttackForced_83_36_26_41_46
import Cube5.EAttackForced_83_46_26_36_41

namespace Cube5.CenterTriangle.Sharp.Seat

private theorem add {e : Row} {es : List Row}
    (solved : Case e) (rest : ∀ a ∈ es, Case a) : ∀ a ∈ e :: es, Case a := by
  intro a m
  rcases List.mem_cons.mp m with rfl | more
  · exact solved
  · exact rest _ more

theorem forcedChecked : AllCases := by
  unfold AllCases records
  refine add EAttack.forced_41_2_32_92_122 ?_
  refine add EAttack.forced_41_4_29_54_79 ?_
  refine add EAttack.forced_41_5_57_83_109 ?_
  refine add EAttack.forced_41_6_56_81_106 ?_
  refine add EAttack.forced_41_10_36_88_114 ?_
  refine add EAttack.forced_41_12_37_87_112 ?_
  refine add EAttack.forced_41_14_38_86_110 ?_
  refine add EAttack.forced_41_22_42_82_102 ?_
  refine add EAttack.forced_41_25_37_43_49 ?_
  refine add EAttack.forced_41_29_4_54_79 ?_
  refine add EAttack.forced_41_32_2_92_122 ?_
  refine add EAttack.forced_41_36_10_88_114 ?_
  refine add EAttack.forced_41_37_12_87_112 ?_
  refine add EAttack.forced_41_37_25_43_49 ?_
  refine add EAttack.forced_41_38_14_86_110 ?_
  refine add EAttack.forced_41_42_22_82_102 ?_
  refine add EAttack.forced_41_43_25_37_49 ?_
  refine add EAttack.forced_41_49_25_37_43 ?_
  refine add EAttack.forced_41_50_56_68_74 ?_
  refine add EAttack.forced_41_52_57_67_72 ?_
  refine add EAttack.forced_41_54_4_29_79 ?_
  refine add EAttack.forced_41_54_58_66_70 ?_
  refine add EAttack.forced_41_56_6_81_106 ?_
  refine add EAttack.forced_41_56_50_68_74 ?_
  refine add EAttack.forced_41_57_5_83_109 ?_
  refine add EAttack.forced_41_57_52_67_72 ?_
  refine add EAttack.forced_41_58_54_66_70 ?_
  refine add EAttack.forced_41_60_61_63_64 ?_
  refine add EAttack.forced_41_61_60_63_64 ?_
  refine add EAttack.forced_41_63_60_61_64 ?_
  refine add EAttack.forced_41_64_60_61_63 ?_
  refine add EAttack.forced_41_66_54_58_70 ?_
  refine add EAttack.forced_41_67_52_57_72 ?_
  refine add EAttack.forced_41_68_50_56_74 ?_
  refine add EAttack.forced_41_70_54_58_66 ?_
  refine add EAttack.forced_41_72_52_57_67 ?_
  refine add EAttack.forced_41_74_50_56_68 ?_
  refine add EAttack.forced_41_79_4_29_54 ?_
  refine add EAttack.forced_41_81_6_56_106 ?_
  refine add EAttack.forced_41_82_22_42_102 ?_
  refine add EAttack.forced_41_83_5_57_109 ?_
  refine add EAttack.forced_41_86_14_38_110 ?_
  refine add EAttack.forced_41_87_12_37_112 ?_
  refine add EAttack.forced_41_88_10_36_114 ?_
  refine add EAttack.forced_41_92_2_32_122 ?_
  refine add EAttack.forced_41_100_101_102_103 ?_
  refine add EAttack.forced_41_101_100_102_103 ?_
  refine add EAttack.forced_41_102_22_42_82 ?_
  refine add EAttack.forced_41_102_100_101_103 ?_
  refine add EAttack.forced_41_103_100_101_102 ?_
  refine add EAttack.forced_41_106_6_56_81 ?_
  refine add EAttack.forced_41_109_5_57_83 ?_
  refine add EAttack.forced_41_109_114_119_124 ?_
  refine add EAttack.forced_41_110_14_38_86 ?_
  refine add EAttack.forced_41_112_12_37_87 ?_
  refine add EAttack.forced_41_114_10_36_88 ?_
  refine add EAttack.forced_41_114_109_119_124 ?_
  refine add EAttack.forced_41_119_109_114_124 ?_
  refine add EAttack.forced_41_122_2_32_92 ?_
  refine add EAttack.forced_83_26_36_41_46 ?_
  refine add EAttack.forced_83_36_26_41_46 ?_
  refine add EAttack.forced_83_46_26_36_41 ?_
  simp

theorem remaining (quiet : QuietPlan) : Anchor := anchor forcedChecked quiet

end Cube5.CenterTriangle.Sharp.Seat

#print axioms Cube5.CenterTriangle.Sharp.Seat.forcedChecked
#print axioms Cube5.CenterTriangle.Sharp.Seat.remaining

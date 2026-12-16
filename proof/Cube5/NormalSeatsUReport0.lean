import Cube5.NormalSeatsUComplete0
import Cube5.NormalSeatsUComplete1
import Cube5.NormalSeatsUComplete2
import Cube5.NormalSeatsUComplete3
import Cube5.NormalSeatsUComplete4

namespace Cube5.NormalSeats
set_option maxRecDepth 25000
set_option maxHeartbeats 24000000

theorem uirect_1_6 : Secured 1 6 1329227995784915872903807060280344576 :=
  (recover U.solved_1_6_120 move0 1 6 120 (by decide +kernel))

theorem uirect_1_14 : Secured 1 14 1329227995784915872903807060280344576 :=
  (recover U.solved_1_14_120 move0 1 14 120 (by decide +kernel))

theorem uirect_1_15 : Secured 1 15 1329227995784915872903807060280344576 :=
  (recover U.solved_1_15_120 move0 1 15 120 (by decide +kernel))

theorem uirect_1_16 : Secured 1 16 1329227995784915872903807060280344576 :=
  (recover U.solved_1_16_120 move0 1 16 120 (by decide +kernel))

theorem uirect_1_19 : Secured 1 19 1329227995784915872903807060280344576 :=
  (recover U.solved_1_19_120 move0 1 19 120 (by decide +kernel))

theorem uirect_1_20 : Secured 1 20 1329227995784915872903807060280344576 :=
  (recover U.solved_1_100_120 move1 1 20 120 (by decide +kernel))

theorem uirect_1_21 : Secured 1 21 1329227995784915872903807060280344576 :=
  (recover U.solved_1_21_120 move0 1 21 120 (by decide +kernel))

theorem uirect_1_23 : Secured 1 23 1329227995784915872903807060280344576 :=
  (recover U.solved_1_23_120 move0 1 23 120 (by decide +kernel))

theorem uirect_1_41 : Secured 1 41 1329227995784915872903807060280344576 :=
  (recover U.solved_1_41_120 move0 1 41 120 (by decide +kernel))

theorem uirect_1_67 : Secured 1 67 1329227995784915872903807060280344576 :=
  (recover U.solved_1_67_120 move0 1 67 120 (by decide +kernel))

theorem uirect_1_69 : Secured 1 69 1329227995784915872903807060280344576 :=
  (recover U.solved_1_69_120 move0 1 69 120 (by decide +kernel))

theorem uirect_1_96 : Secured 1 96 1329227995784915872903807060280344576 :=
  (recover U.solved_1_96_120 move0 1 96 120 (by decide +kernel))

theorem uirect_1_99 : Secured 1 99 1329227995784915872903807060280344576 :=
  (recover U.solved_1_99_120 move0 1 99 120 (by decide +kernel))

theorem uirect_1_120 : Secured 1 120 30033557832529574182874042251106435140 :=
  (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_2_120 move0 1 120 2 (by decide +kernel)) (recover U.solved_1_6_120 move0 1 120 6 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_1_14_120 move0 1 120 14 (by decide +kernel)) (recover U.solved_1_15_120 move0 1 120 15 (by decide +kernel)))) (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_16_120 move0 1 120 16 (by decide +kernel)) (recover U.solved_1_19_120 move0 1 120 19 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_1_100_120 move1 1 120 20 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_1_21_120 move0 1 120 21 (by decide +kernel)) (recover U.solved_1_23_120 move0 1 120 23 (by decide +kernel)))))) (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_6_120 move1 1 120 26 (by decide +kernel)) (recover U.solved_1_32_120 move0 1 120 32 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_1_41_120 move0 1 120 41 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_1_14_120 move1 1 120 54 (by decide +kernel)) (recover U.solved_1_67_120 move0 1 120 67 (by decide +kernel))))) (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_69_120 move0 1 120 69 (by decide +kernel)) (recover U.solved_1_70_120 move0 1 120 70 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_1_15_120 move1 1 120 75 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_1_16_120 move1 1 120 76 (by decide +kernel)) (recover U.solved_1_19_120 move1 1 120 79 (by decide +kernel))))))) (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_41_120 move1 1 120 81 (by decide +kernel)) (recover U.solved_1_67_120 move1 1 120 87 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_1_69_120 move1 1 120 89 (by decide +kernel)) (recover U.solved_1_90_120 move0 1 120 90 (by decide +kernel)))) (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_93_120 move0 1 120 93 (by decide +kernel)) (recover U.solved_1_94_120 move0 1 120 94 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_1_95_120 move0 1 120 95 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_1_96_120 move0 1 120 96 (by decide +kernel)) (recover U.solved_1_99_120 move0 1 120 99 (by decide +kernel)))))) (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_100_120 move0 1 120 100 (by decide +kernel)) (recover U.solved_1_21_120 move1 1 120 101 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_1_23_120 move1 1 120 103 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_1_70_120 move1 1 120 110 (by decide +kernel)) (recover U.solved_1_95_120 move1 1 120 115 (by decide +kernel))))) (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_96_120 move1 1 120 116 (by decide +kernel)) (recover U.solved_1_99_120 move1 1 120 119 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_1_120_121 move0 1 120 121 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_1_120_122 move0 1 120 122 (by decide +kernel)) (recover U.solved_1_120_124 move0 1 120 124 (by decide +kernel))))))))

theorem uirect_2_120 : Secured 2 120 2658455991570436208717421435148566530 :=
  (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_2_120 move0 2 120 1 (by decide +kernel)) (recover U.solved_1_14_120 move2 2 120 19 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_1_14_120 move4 2 120 79 (by decide +kernel)) (recover U.solved_2_120_121 move0 2 120 121 (by decide +kernel))))

theorem uirect_3_120 : Secured 3 120 23926103924128485712268527085046202368 :=
  (NetStamp.Single.combine (recover U.solved_3_120_121 move0 3 120 121 (by decide +kernel)) (recover U.solved_3_120_124 move0 3 120 124 (by decide +kernel)))

theorem uirect_5_120 : Secured 5 120 41538374868278621028243970634285056 :=
  (NetStamp.Single.combine (recover U.solved_1_23_120 move2 5 120 19 (by decide +kernel)) (recover U.solved_5_115_120 move0 5 120 115 (by decide +kernel)))

theorem uirect_6_120 : Secured 6 120 2699996901739310823294661084600860674 :=
  (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_6_120 move0 6 120 1 (by decide +kernel)) (recover U.solved_6_101_120 move0 6 120 101 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_6_115_120 move0 6 120 115 (by decide +kernel)) (recover U.solved_6_120_121 move0 6 120 121 (by decide +kernel))))

theorem uirect_7_120 : Secured 7 120 41538374868278621028243970633760768 :=
  (recover U.solved_7_115_120 move0 7 120 115 (by decide +kernel))

theorem uirect_10_120 : Secured 10 120 41538374868278621028243970633760768 :=
  (recover U.solved_10_115_120 move0 10 120 115 (by decide +kernel))

theorem uirect_15_20 : Secured 15 20 1329227995784915872903807060280344576 :=
  (recover U.solved_75_100_120 move1 15 20 120 (by decide +kernel))

theorem uirect_15_21 : Secured 15 21 1329227995784915872903807060280344576 :=
  (recover U.solved_15_21_120 move0 15 21 120 (by decide +kernel))

theorem uirect_15_41 : Secured 15 41 1329227995784915872903807060280344576 :=
  (recover U.solved_15_41_120 move0 15 41 120 (by decide +kernel))

theorem uirect_15_44 : Secured 15 44 1329227995784915872903807060280344576 :=
  (recover U.solved_6_101_120 move3 15 44 120 (by decide +kernel))

theorem uirect_15_61 : Secured 15 61 1329227995784915872903807060280344576 :=
  (recover U.solved_15_61_120 move0 15 61 120 (by decide +kernel))

theorem uirect_15_81 : Secured 15 81 1329227995784915872903807060280344576 :=
  (recover U.solved_15_81_120 move0 15 81 120 (by decide +kernel))

theorem uirect_15_93 : Secured 15 93 1329227995784915872903807060280344576 :=
  (recover U.solved_15_93_120 move0 15 93 120 (by decide +kernel))

theorem uirect_15_95 : Secured 15 95 1329227995784915872903807060280344576 :=
  (recover U.solved_15_95_120 move0 15 95 120 (by decide +kernel))

theorem uirect_15_99 : Secured 15 99 1329227995784915872903807060280344576 :=
  (recover U.solved_15_99_120 move0 15 99 120 (by decide +kernel))

theorem uirect_15_100 : Secured 15 100 1329227995784915872903807060280344576 :=
  (recover U.solved_15_100_120 move0 15 100 120 (by decide +kernel))

theorem uirect_15_116 : Secured 15 116 1329227995784915872903807060280344576 :=
  (recover U.solved_15_116_120 move0 15 116 120 (by decide +kernel))

theorem uirect_15_119 : Secured 15 119 1329227995784915872903807060280344576 :=
  (recover U.solved_15_119_120 move0 15 119 120 (by decide +kernel))

theorem uirect_15_120 : Secured 15 120 29990711161156711162465403012686282754 :=
  (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_15_120 move0 15 120 1 (by decide +kernel)) (recover U.solved_1_21_120 move2 15 120 19 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_75_100_120 move1 15 120 20 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_15_21_120 move0 15 120 21 (by decide +kernel)) (recover U.solved_15_41_120 move0 15 120 41 (by decide +kernel))))) (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_6_101_120 move3 15 120 44 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_15_61_120 move0 15 120 61 (by decide +kernel)) (recover U.solved_15_70_120 move0 15 120 70 (by decide +kernel)))) (NetStamp.Single.combine (recover U.solved_15_75_120 move0 15 120 75 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_1_99_120 move4 15 120 79 (by decide +kernel)) (recover U.solved_15_81_120 move0 15 120 81 (by decide +kernel)))))) (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_15_87_120 move0 15 120 87 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_15_93_120 move0 15 120 93 (by decide +kernel)) (recover U.solved_15_94_120 move0 15 120 94 (by decide +kernel)))) (NetStamp.Single.combine (recover U.solved_15_95_120 move0 15 120 95 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_15_99_120 move0 15 120 99 (by decide +kernel)) (recover U.solved_15_100_120 move0 15 120 100 (by decide +kernel))))) (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_15_99_120 move4 15 120 101 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_15_116_120 move0 15 120 116 (by decide +kernel)) (recover U.solved_15_119_120 move0 15 120 119 (by decide +kernel)))) (NetStamp.Single.combine (recover U.solved_15_120_121 move0 15 120 121 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_15_120_122 move0 15 120 122 (by decide +kernel)) (recover U.solved_15_120_124 move0 15 120 124 (by decide +kernel)))))))

theorem uirect_15_124 : Secured 15 124 1329227995784915872903807060280344576 :=
  (recover U.solved_15_120_124 move0 15 124 120 (by decide +kernel))

theorem uirect_16_120 : Secured 16 120 3364610939246454479788540726100885506 :=
  (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_16_120 move0 16 120 1 (by decide +kernel)) (recover U.solved_1_16_120 move2 16 120 19 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_1_94_120 move4 16 120 79 (by decide +kernel)) (recover U.solved_16_95_120 move0 16 120 95 (by decide +kernel)))) (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_15_94_120 move4 16 120 101 (by decide +kernel)) (recover U.solved_16_115_120 move0 16 120 115 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_15_94_120 move5 16 120 119 (by decide +kernel)) (recover U.solved_16_115_120 move2 16 120 121 (by decide +kernel)))))

theorem uirect_17_120 : Secured 17 120 39614685720041976111359328256 :=
  (NetStamp.Single.combine (recover U.solved_1_69_120 move5 17 120 79 (by decide +kernel)) (recover U.solved_11_95_120 move2 17 120 95 (by decide +kernel)))

theorem uirect_20_87 : Secured 20 87 1329227995784915872903807060280344576 :=
  (recover U.solved_61_120_124 move4 20 87 120 (by decide +kernel))

theorem uirect_20_120 : Secured 20 120 3364611573226536058337432868298981378 :=
  (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_100_120 move1 20 120 1 (by decide +kernel)) (recover U.solved_75_100_120 move1 20 120 15 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_1_100_120 move3 20 120 19 (by decide +kernel)) (recover U.solved_75_100_120 move3 20 120 21 (by decide +kernel)))) (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_3_120_124 move4 20 120 29 (by decide +kernel)) (recover U.solved_100_105_120 move1 20 120 45 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_100_110_120 move1 20 120 70 (by decide +kernel)) (recover U.solved_15_100_120 move1 20 120 75 (by decide +kernel))))) (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_120_124 move4 20 120 79 (by decide +kernel)) (recover U.solved_61_120_124 move4 20 120 87 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_100_115_120 move1 20 120 95 (by decide +kernel)) (recover U.solved_15_100_120 move3 20 120 99 (by decide +kernel)))) (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_15_120_124 move4 20 120 101 (by decide +kernel)) (recover U.solved_95_100_120 move1 20 120 115 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_15_120_124 move5 20 120 119 (by decide +kernel)) (recover U.solved_95_100_120 move3 20 120 121 (by decide +kernel))))))

theorem uirect_32_120 : Secured 32 120 2658455991569831745807614120560689154 :=
  (NetStamp.Single.combine (recover U.solved_1_32_120 move0 32 120 1 (by decide +kernel)) (recover U.solved_32_120_121 move0 32 120 121 (by decide +kernel)))

theorem uirect_35_120 : Secured 35 120 39614081257132168796771975168 :=
  (recover U.solved_35_95_120 move0 35 120 95 (by decide +kernel))

theorem uirect_40_120 : Secured 40 120 41538414482359878160412767405735936 :=
  (NetStamp.Single.combine (recover U.solved_40_95_120 move0 40 120 95 (by decide +kernel)) (recover U.solved_40_115_120 move0 40 120 115 (by decide +kernel)))

theorem uirect_85_120 : Secured 85 120 2658455991569831745807614120560689152 :=
  (recover U.solved_65_120_121 move1 85 120 121 (by decide +kernel))

theorem uirect_87_120 : Secured 87 120 3364610939245850016878735610539966466 :=
  (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_67_120 move1 87 120 1 (by decide +kernel)) (recover U.solved_15_87_120 move0 87 120 15 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_1_67_120 move3 87 120 19 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_61_120_124 move4 87 120 20 (by decide +kernel)) (recover U.solved_15_87_120 move2 87 120 21 (by decide +kernel))))) (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_41_87_120 move0 87 120 41 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_61_120_121 move4 87 120 95 (by decide +kernel)) (recover U.solved_15_61_120 move4 87 120 101 (by decide +kernel)))) (NetStamp.Single.combine (recover U.solved_61_95_120 move4 87 120 115 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_15_61_120 move5 87 120 119 (by decide +kernel)) (recover U.solved_61_95_120 move5 87 120 121 (by decide +kernel))))))

theorem uirect_90_120 : Secured 90 120 3323070623288194259284025713640341506 :=
  (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_90_120 move0 90 120 1 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_1_96_120 move2 90 120 19 (by decide +kernel)) (recover U.solved_1_96_120 move4 90 120 79 (by decide +kernel)))) (NetStamp.Single.combine (recover U.solved_15_116_120 move3 90 120 99 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_15_116_120 move5 90 120 119 (by decide +kernel)) (recover U.solved_90_120_121 move0 90 120 121 (by decide +kernel)))))

theorem uirect_93_61 : Secured 93 61 1329227995784915872903807060280344576 :=
  (recover U.solved_41_87_120 move3 93 61 120 (by decide +kernel))

theorem uirect_93_120 : Secured 93 120 3364611573071792375140947440830021634 :=
  (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_93_120 move0 93 120 1 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_15_93_120 move0 93 120 15 (by decide +kernel)) (recover U.solved_1_41_120 move3 93 120 19 (by decide +kernel)))) (NetStamp.Single.combine (recover U.solved_15_81_120 move2 93 120 21 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_41_87_120 move3 93 120 61 (by decide +kernel)) (recover U.solved_15_93_120 move1 93 120 75 (by decide +kernel))))) (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_1_41_120 move5 93 120 79 (by decide +kernel)) (NetStamp.Single.combine (recover U.solved_41_115_120 move3 93 120 95 (by decide +kernel)) (recover U.solved_15_41_120 move3 93 120 99 (by decide +kernel)))) (NetStamp.Single.combine (NetStamp.Single.combine (recover U.solved_15_81_120 move4 93 120 101 (by decide +kernel)) (recover U.solved_41_115_120 move5 93 120 115 (by decide +kernel))) (NetStamp.Single.combine (recover U.solved_15_41_120 move5 93 120 119 (by decide +kernel)) (recover U.solved_41_95_120 move3 93 120 121 (by decide +kernel))))))

end Cube5.NormalSeats

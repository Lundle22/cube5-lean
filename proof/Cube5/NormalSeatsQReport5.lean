import Cube5.NormalSeatsQComplete17
import Cube5.NormalSeatsQComplete18
import Cube5.NormalSeatsQComplete19
import Cube5.NormalSeatsQComplete21
import Cube5.NormalSeatsQComplete22
import Cube5.NormalSeatsQComplete23
import Cube5.NormalSeatsQComplete25
import Cube5.NormalSeatsQComplete39
import Cube5.NormalSeatsQComplete41
import Cube5.NormalSeatsQComplete48
import Cube5.NormalSeatsQComplete50
import Cube5.NormalSeatsQComplete53
import Cube5.NormalSeatsQComplete57
import Cube5.NormalSeatsQComplete58
import Cube5.NormalSeatsQComplete59
import Cube5.NormalSeatsQComplete60
import Cube5.NormalSeatsQComplete61
import Cube5.NormalSeatsQComplete62
import Cube5.NormalSeatsQComplete67
import Cube5.NormalSeatsQComplete68

namespace Cube5.NormalSeats
set_option maxRecDepth 25000
set_option maxHeartbeats 24000000

theorem qirect_40_80 : Secured 40 80 2658455991569831745807614120560689152 :=
  (recover Q.solved_40_80_121 move0 40 80 121 (by decide +kernel))

theorem qirect_85_56 : Secured 85 56 41538374868278621028243970633760768 :=
  (recover Q.solved_36_65_95 move1 85 56 115 (by decide +kernel))

theorem qirect_85_98 : Secured 85 98 39614081257132168796771975168 :=
  (recover Q.solved_40_115_117 move3 85 98 95 (by decide +kernel))

theorem qirect_85_106 : Secured 85 106 664613997892457936451903530140696578 :=
  (NetStamp.Single.combine (recover Q.solved_1_46_65 move1 85 106 1 (by decide +kernel)) (NetStamp.Single.combine (recover Q.solved_1_97_118 move2 85 106 19 (by decide +kernel)) (recover Q.solved_15_80_111 move5 85 106 119 (by decide +kernel))))

theorem qirect_87_118 : Secured 87 118 2658458526871032202266417113967099906 :=
  (NetStamp.Single.combine (recover Q.solved_1_67_98 move1 87 118 1 (by decide +kernel)) (NetStamp.Single.combine (recover Q.solved_15_61_80 move4 87 118 101 (by decide +kernel)) (recover Q.solved_40_61_95 move5 87 118 121 (by decide +kernel))))

theorem qirect_90_61 : Secured 90 61 41538414482359878160412767405735936 :=
  (NetStamp.Single.combine (recover Q.solved_61_90_95 move0 90 61 95 (by decide +kernel)) (recover Q.solved_61_90_95 move1 90 61 115 (by decide +kernel)))

theorem qirect_90_81 : Secured 90 81 789231657953897892214840819070795776 :=
  (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine (recover Q.solved_1_93_96 move2 90 81 19 (by decide +kernel)) (recover Q.solved_41_81_90 move0 90 81 41 (by decide +kernel))) (NetStamp.Single.combine (recover Q.solved_10_41_90 move1 90 81 50 (by decide +kernel)) (NetStamp.Single.combine (recover Q.solved_10_93_116 move3 90 81 74 (by decide +kernel)) (recover Q.solved_15_41_90 move1 90 81 75 (by decide +kernel))))) (NetStamp.Single.combine (NetStamp.Single.combine (recover Q.solved_1_41_96 move4 90 81 79 (by decide +kernel)) (NetStamp.Single.combine (recover Q.solved_41_61_96 move4 90 81 87 (by decide +kernel)) (recover Q.solved_15_41_96 move4 90 81 101 (by decide +kernel)))) (NetStamp.Single.combine (recover Q.solved_41_90_95 move1 90 81 115 (by decide +kernel)) (NetStamp.Single.combine (recover Q.solved_41_90_96 move1 90 81 116 (by decide +kernel)) (recover Q.solved_15_81_116 move5 90 81 119 (by decide +kernel))))))

theorem qirect_90_83 : Secured 90 83 633825300114114700748351602688 :=
  (recover Q.solved_15_43_116 move3 90 83 99 (by decide +kernel))

theorem qirect_90_86 : Secured 90 86 2658455991569831745807614120560689152 :=
  (recover Q.solved_66_90_121 move1 90 86 121 (by decide +kernel))

theorem qirect_92_57 : Secured 92 57 604462909807314587353088 :=
  (recover Q.solved_1_37_86 move4 92 57 79 (by decide +kernel))

theorem qirect_92_72 : Secured 92 72 604462909807314587353088 :=
  (recover Q.solved_1_66_72 move5 92 72 79 (by decide +kernel))

theorem qirect_92_85 : Secured 92 85 706153006586036671594848249125666816 :=
  (NetStamp.Single.combine (NetStamp.Single.combine (recover Q.solved_11_86_97 move2 92 85 17 (by decide +kernel)) (recover Q.solved_15_66_117 move3 92 85 99 (by decide +kernel))) (NetStamp.Single.combine (recover Q.solved_65_92_95 move1 92 85 115 (by decide +kernel)) (recover Q.solved_15_66_111 move5 92 85 119 (by decide +kernel))))

theorem qirect_92_86 : Secured 92 86 664616572808344112952682634905911296 :=
  (NetStamp.Single.combine (NetStamp.Single.combine (recover Q.solved_1_66_86 move4 92 86 79 (by decide +kernel)) (recover Q.solved_66_86_121 move4 92 86 95 (by decide +kernel))) (NetStamp.Single.combine (recover Q.solved_15_66_86 move4 92 86 101 (by decide +kernel)) (recover Q.solved_15_66_86 move5 92 86 119 (by decide +kernel))))

theorem qirect_92_87 : Secured 92 87 41538374868278621028243970633760768 :=
  (recover Q.solved_61_66_115 move5 92 87 115 (by decide +kernel))

theorem qirect_92_98 : Secured 92 98 633825904577024508062938955776 :=
  (NetStamp.Single.combine (recover Q.solved_1_46_66 move5 92 98 79 (by decide +kernel)) (recover Q.solved_15_40_66 move3 92 98 99 (by decide +kernel)))

theorem qirect_93_46 : Secured 93 46 2658456031184517465849590231922114560 :=
  (NetStamp.Single.combine (NetStamp.Single.combine (recover Q.solved_15_40_81 move2 93 46 21 (by decide +kernel)) (recover Q.solved_1_41_98 move5 93 46 79 (by decide +kernel))) (NetStamp.Single.combine (recover Q.solved_40_81_95 move2 93 46 95 (by decide +kernel)) (recover Q.solved_40_81_115 move2 93 46 121 (by decide +kernel))))

theorem qirect_93_57 : Secured 93 57 2658455991569831745807614120562786304 :=
  (NetStamp.Single.combine (recover Q.solved_15_63_81 move2 93 57 21 (by decide +kernel)) (recover Q.solved_37_81_115 move4 93 57 121 (by decide +kernel)))

theorem qirect_93_71 : Secured 93 71 2658455991569831745807614120561213440 :=
  (NetStamp.Single.combine (recover Q.solved_1_41_85 move3 93 71 19 (by decide +kernel)) (recover Q.solved_41_85_95 move3 93 71 121 (by decide +kernel)))

theorem qirect_93_72 : Secured 93 72 2097152 :=
  (recover Q.solved_15_60_81 move2 93 72 21 (by decide +kernel))

theorem qirect_93_73 : Secured 93 73 524288 :=
  (recover Q.solved_1_35_41 move3 93 73 19 (by decide +kernel))

theorem qirect_93_81 : Secured 93 81 83076749736557242056487941267521536 :=
  (recover Q.solved_41_81_90 move4 93 81 116 (by decide +kernel))

theorem qirect_93_86 : Secured 93 86 2658456031183950781871645874494373888 :=
  (NetStamp.Single.combine (recover Q.solved_15_66_93 move1 93 86 75 (by decide +kernel)) (NetStamp.Single.combine (recover Q.solved_41_86_121 move5 93 86 95 (by decide +kernel)) (recover Q.solved_41_86_95 move5 93 86 121 (by decide +kernel))))

theorem qirect_93_87 : Secured 93 87 79247807558833075317632925696 :=
  (NetStamp.Single.combine (recover Q.solved_6_61_81 move4 93 87 78 (by decide +kernel)) (NetStamp.Single.combine (recover Q.solved_6_41_61 move5 93 87 84 (by decide +kernel)) (recover Q.solved_41_61_96 move5 93 87 96 (by decide +kernel))))

theorem qirect_93_88 : Secured 93 88 673439381371246869545123577856 :=
  (NetStamp.Single.combine (recover Q.solved_36_41_121 move5 93 88 95 (by decide +kernel)) (recover Q.solved_15_41_42 move3 93 88 99 (by decide +kernel)))

theorem qirect_93_98 : Secured 93 98 2658456031184517465849590231920017408 :=
  (NetStamp.Single.combine (recover Q.solved_1_41_46 move5 93 98 79 (by decide +kernel)) (NetStamp.Single.combine (recover Q.solved_40_41_115 move3 93 98 95 (by decide +kernel)) (recover Q.solved_40_41_95 move3 93 98 121 (by decide +kernel))))

end Cube5.NormalSeats

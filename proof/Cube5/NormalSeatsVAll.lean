import Cube5.NormalSeatsVReport0
import Cube5.NormalSeatsBank

namespace Cube5.NormalSeats
set_option maxRecDepth 24000
set_option maxHeartbeats 40000000
def vPack0 : Bank := [
  ((1,61),2658455991569831745807614122708172800),
  ((2,32),5316911988091423648756749340717875200),
  ((2,92),5316911983139663491615228245416345600),
  ((10,36),20769187743624320335467054041661440),
  ((10,88),20769187434139310514122054036357120),
  ((10,114),309485009821345137444257792),
  ((12,37),5192297013277332539203030691610624),
  ((12,87),5192296858534827628530633768173568),
  ((12,112),154742504910672671801344000),
  ((16,66),83076749736557242056490140290777088),
  ((31,61),2658455991569831745807614120560689154),
  ((32,92),5316911983139663491615228241121378308),
  ((37,87),5192296858534827628530496329224192),
  ((37,112),154742504910672534362394624),
  ((87,112),137438957568),
  ((90,92),29710560942849126597578981376)]
theorem vPack0_ok : Sound vPack0 :=
  (add virect_1_61 (add virect_2_32 (add virect_2_92 (add virect_10_36 (add virect_10_88 (add virect_10_114 (add virect_12_37 (add virect_12_87 (add virect_12_112 (add virect_16_66 (add virect_31_61 (add virect_32_92 (add virect_37_87 (add virect_37_112 (add virect_87_112 (add virect_90_92 empty))))))))))))))))
def vBank : Bank := vPack0
theorem vOk : Sound vBank := vPack0_ok
theorem vReduce : Left (found vBank) → Seats := close (read vOk)

end Cube5.NormalSeats
#print axioms Cube5.NormalSeats.vReduce

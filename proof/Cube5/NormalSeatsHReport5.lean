import Cube5.NormalSeatsSym
import Cube5.NormalSeatsHBatch0
import Cube5.NormalSeatsHBatch2

namespace Cube5.NormalSeats
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
theorem hirect_93_120 : Secured 93 120 20769187434158199980053463897735172 :=
  (NetStamp.Single.combine (deliver H.claim10 move0 93 120 2 (by decide +kernel)) (NetStamp.Single.combine (deliver H.claim52 move1 93 120 74 (by decide +kernel)) (deliver H.claim52 move0 93 120 114 (by decide +kernel))))

end Cube5.NormalSeats

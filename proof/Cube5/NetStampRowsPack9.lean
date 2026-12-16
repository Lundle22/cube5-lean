import Cube5.NetStampRowsExpand
import Cube5.NetworkPack9

noncomputable section
namespace Cube5.Network.Batch9
open Cube5.NetStamp.Rows
set_option maxHeartbeats 80000000
set_option maxRecDepth 25000

def board180 : Board := [(plane% 3894866404798531287215542276194320),(plane% 1163075140041264354178167186295390224),(plane% 14715375074219004528485785719444349258),(plane% 4)]
theorem ready180 : Ready board180 :=
  NetStamp.Rows.certify (p := ⟨spec180,pool180,layout180⟩) works180 board180 (by decide +kernel)

def board181 : Board := [(plane% 14632217145132965198190059405306757120),(plane% 293407914215882643754635741950023682),(plane% 316912650057057350374175801344),(plane% 549755813888),(plane% 2380152403537168386),(plane% 8388616)]
theorem ready181 : Ready board181 :=
  NetStamp.Rows.certify (p := ⟨spec181,pool181,layout181⟩) works181 board181 (by decide +kernel)

def board182 : Board := [(plane% 595103818345928989246016217552945408),(plane% 2432167141873485189481056),(plane% 16384),(plane% 302262883273656901406746)]
theorem ready182 : Ready board182 :=
  NetStamp.Rows.certify (p := ⟨spec182,pool182,layout182⟩) works182 board182 (by decide +kernel)

def board183 : Board := [(plane% 15216351226337701123836851186791383040),(plane% 40564819207303340847894502572032),(plane% 549755813888),(plane% 1090858375970816),(plane% 8),(plane% 576460752303424194)]
theorem ready183 : Ready board183 :=
  NetStamp.Rows.certify (p := ⟨spec183,pool183,layout183⟩) works183 board183 (by decide +kernel)

def board184 : Board := [(plane% 5070602400912917605986812821504),(plane% 673594161655089405036647677952),(plane% 1870849463117456040566421614685093888),(plane% 86605898942854789542822529546060394),(plane% 4)]
theorem ready184 : Ready board184 :=
  NetStamp.Rows.certify (p := ⟨spec184,pool184,layout184⟩) works184 board184 (by decide +kernel)

def board185 : Board := [(plane% 2201533908909473837142147648851050496),(plane% 731528712265239363592),(plane% 17179869184),(plane% 16384),(plane% 96679274680061002149012408457233126)]
theorem ready185 : Ready board185 :=
  NetStamp.Rows.certify (p := ⟨spec185,pool185,layout185⟩) works185 board185 (by decide +kernel)

def board186 : Board := [(plane% 13884607844055014683421629029302665216),(plane% 295147905179352825856),(plane% 28823037615171174400),(plane% 710047884317223122466649477415995474),(plane% 264)]
theorem ready186 : Ready board186 :=
  NetStamp.Rows.certify (p := ⟨spec186,pool186,layout186⟩) works186 board186 (by decide +kernel)

def board187 : Board := [(plane% 921182131733233597059310813184),(plane% 58835025531968159744),(plane% 1881436879653936251866203719895097352),(plane% 1237940039285698034833981440),(plane% 512)]
theorem ready187 : Ready board187 :=
  NetStamp.Rows.certify (p := ⟨spec187,pool187,layout187⟩) works187 board187 (by decide +kernel)

def board188 : Board := [(plane% 618970019642690137449562112),(plane% 592345237178284642808585825774731328),(plane% 2596316954584803314111835434909960),(plane% 178418939298510938386591322118)]
theorem ready188 : Ready board188 :=
  NetStamp.Rows.certify (p := ⟨spec188,pool188,layout188⟩) works188 board188 (by decide +kernel)

def board189 : Board := [(plane% 1237977818217243232060833792),(plane% 9905938461070185570662088704),(plane% 36028797018963968),(plane% 34359738368),(plane% 295147914113120501768),(plane% 79228162809413166500877373710)]
theorem ready189 : Ready board189 :=
  NetStamp.Rows.certify (p := ⟨spec189,pool189,layout189⟩) works189 board189 (by decide +kernel)

def board190 : Board := [(plane% 30357981330187653356516200375520330464),(plane% 2661146580126506641829411729023437034),(plane% 18014398509481984),(plane% 557056),(plane% 4096)]
theorem ready190 : Ready board190 :=
  NetStamp.Rows.certify (p := ⟨spec190,pool190,layout190⟩) works190 board190 (by decide +kernel)

def board191 : Board := [(plane% 162259276829213363391578010288128),(plane% 1298708698231708733861915223139328),(plane% 1298242767944959789053635477906432),(plane% 1298193095563104531694177158702144),(plane% 904)]
theorem ready191 : Ready board191 :=
  NetStamp.Rows.certify (p := ⟨spec191,pool191,layout191⟩) works191 board191 (by decide +kernel)

def board192 : Board := [(plane% 343016112454897384643082467513041160),(plane% 34359738368),(plane% 26234162275036231428061448148215136256),(plane% 79251134466094566377613453642)]
theorem ready192 : Ready board192 :=
  NetStamp.Rows.certify (p := ⟨spec192,pool192,layout192⟩) works192 board192 (by decide +kernel)

def board193 : Board := [(plane% 166153499473114484112975882535043072),(plane% 10384593717069655257060992658440192),(plane% 21591310416381563671203917954126632),(plane% 18014398509481984),(plane% 281474976710656),(plane% 4),(plane% 2596227657429928078673210454837250)]
theorem ready193 : Ready board193 :=
  NetStamp.Rows.certify (p := ⟨spec193,pool193,layout193⟩) works193 board193 (by decide +kernel)

def board194 : Board := [(plane% 1298074253359485934293500146221056),(plane% 22528038093861752316562258289876697656),(plane% 16384),(plane% 4),(plane% 2097154)]
theorem ready194 : Ready board194 :=
  NetStamp.Rows.certify (p := ⟨spec194,pool194,layout194⟩) works194 board194 (by decide +kernel)

def board195 : Board := [(plane% 1298074214633706907132624082305024),(plane% 162259276829213363391578010288128),(plane% 19342813113834066795298816),(plane% 363785298652116714702257192077734162),(plane% 293367309046849382870938942422646788)]
theorem ready195 : Ready board195 :=
  NetStamp.Rows.certify (p := ⟨spec195,pool195,layout195⟩) works195 board195 (by decide +kernel)

def board196 : Board := [(plane% 633980080397957236239875702784),(plane% 15259237747619282922777598742378741772),(plane% 19041219224522457600),(plane% 16384),(plane% 2)]
theorem ready196 : Ready board196 :=
  NetStamp.Rows.certify (p := ⟨spec196,pool196,layout196⟩) works196 board196 (by decide +kernel)

def board197 : Board := [(plane% 37150844498063008680008376283508015722),(plane% 10633823966472757504375991715999254538),(plane% 4096),(plane% 4)]
theorem ready197 : Ready board197 :=
  NetStamp.Rows.certify (p := ⟨spec197,pool197,layout197⟩) works197 board197 (by decide +kernel)

def board198 : Board := [(plane% 162259276829213363391578010288128),(plane% 604462909807314587353088),(plane% 68719476736),(plane% 14634831040670635807215963199505006658),(plane% 40853230222237550730013578120)]
theorem ready198 : Ready board198 :=
  NetStamp.Rows.certify (p := ⟨spec198,pool198,layout198⟩) works198 board198 (by decide +kernel)

def board199 : Board := [(plane% 38685626227668133590597632),(plane% 140737488355328),(plane% 22548807271856598532376878718223619066),(plane% 10058300893274054616149917696)]
theorem ready199 : Ready board199 :=
  NetStamp.Rows.certify (p := ⟨spec199,pool199,layout199⟩) works199 board199 (by decide +kernel)

end Cube5.Network.Batch9

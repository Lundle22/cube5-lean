import Cube5.NetStampRowsExpand
import Cube5.NetworkPack7

noncomputable section
namespace Cube5.Network.Batch7
open Cube5.NetStamp.Rows
set_option maxHeartbeats 80000000
set_option maxRecDepth 25000

def board140 : Board := [(plane% 14719228603104468350044455519779815424),(plane% 643883563228456320661259812864),(plane% 79228164876134729815263613698),(plane% 539998874526058108711709399719772160),(plane% 16384),(plane% 8)]
theorem ready140 : Ready board140 :=
  NetStamp.Rows.certify (p := ⟨spec140,pool140,layout140⟩) works140 board140 (by decide +kernel)

def board141 : Board := [(plane% 552046624611534274437197384540586954),(plane% 14707181605898851466547414104113446912),(plane% 1339906684441238481885614915452944),(plane% 725062)]
theorem ready141 : Ready board141 :=
  NetStamp.Rows.certify (p := ⟨spec141,pool141,layout141⟩) works141 board141 (by decide +kernel)

def board142 : Board := [(plane% 18705776775521412655804213768797290496),(plane% 1870524943287172981492875280878829568),(plane% 10368693512897685363867262984),(plane% 512),(plane% 32),(plane% 2097154)]
theorem ready142 : Ready board142 :=
  NetStamp.Rows.certify (p := ⟨spec142,pool142,layout142⟩) works142 board142 (by decide +kernel)

def board143 : Board := [(plane% 34425252690639565603883973818750369792),(plane% 85956851900275779292717249042841600),(plane% 2744128968963818915943619834683588608),(plane% 10096986224353245824307691520),(plane% 295147905179352825856),(plane% 512),(plane% 1048840),(plane% 4)]
theorem ready143 : Ready board143 :=
  NetStamp.Rows.certify (p := ⟨spec143,pool143,layout143⟩) works143 board143 (by decide +kernel)

def board144 : Board := [(plane% 20769187434139340490081105094901760),(plane% 5070602400912917605986812821504),(plane% 604462927821713096835072),(plane% 802378611366997510336974947328),(plane% 3772418),(plane% 9442184),(plane% 1083183400)]
theorem ready144 : Ready board144 :=
  NetStamp.Rows.certify (p := ⟨spec144,pool144,layout144⟩) works144 board144 (by decide +kernel)

def board145 : Board := [(plane% 1173783608582529765922598097963913220),(plane% 79228164875521888422220267520),(plane% 19947276023641948855205904),(plane% 85754029055477485854259949745530946),(plane% 264)]
theorem ready145 : Ready board145 :=
  NetStamp.Rows.certify (p := ⟨spec145,pool145,layout145⟩) works145 board145 (by decide +kernel)

def board146 : Board := [(plane% 14665772530117588311728488362832562754),(plane% 1237940039285945012666269696),(plane% 524288),(plane% 592246360426629071527165741538484232),(plane% 604462909807315124224272)]
theorem ready146 : Ready board146 :=
  NetStamp.Rows.certify (p := ⟨spec146,pool146,layout146⟩) works146 board146 (by decide +kernel)

def board147 : Board := [(plane% 803617761550739655829351563264),(plane% 19342813113834066795299328),(plane% 18014398509481984),(plane% 281474976710656),(plane% 2682105281789077494779815955770908736),(plane% 1210107600185649296675242)]
theorem ready147 : Ready board147 :=
  NetStamp.Rows.certify (p := ⟨spec147,pool147,layout147⟩) works147 board147 (by decide +kernel)

def board148 : Board := [(plane% 20769188053109330156812707989291008),(plane% 162259276829213363391578010288128),(plane% 793713031093151881340060206080),(plane% 2391162024823130947584),(plane% 9916818794095226645811901386)]
theorem ready148 : Ready board148 :=
  NetStamp.Rows.certify (p := ⟨spec148,pool148,layout148⟩) works148 board148 (by decide +kernel)

def board149 : Board := [(plane% 79228164877756342513371711490),(plane% 162418511702469723887953608966272),(plane% 162259276834083447942225407770752),(plane% 20769187434139339337160150243893256),(plane% 2364067796996153412426)]
theorem ready149 : Ready board149 :=
  NetStamp.Rows.certify (p := ⟨spec149,pool149,layout149⟩) works149 board149 (by decide +kernel)

def board150 : Board := [(plane% 15257929808531274916302207743045148936),(plane% 851086160099700761159532544),(plane% 1276625665513049509075783684),(plane% 576460752303493830)]
theorem ready150 : Ready board150 :=
  NetStamp.Rows.certify (p := ⟨spec150,pool150,layout150⟩) works150 board150 (by decide +kernel)

def board151 : Board := [(plane% 38685626227668133590597632),(plane% 10058300893273482870069919744),(plane% 18622781234651431354102068124997124228),(plane% 17592186601472),(plane% 16384),(plane% 633857339039496503881038299152),(plane% 264)]
theorem ready151 : Ready board151 :=
  NetStamp.Rows.certify (p := ⟨spec151,pool151,layout151⟩) works151 board151 (by decide +kernel)

def board152 : Board := [(plane% 803307066720431599795888226312),(plane% 2662634167989287470774486634086793952),(plane% 281474976710656),(plane% 9483824660480),(plane% 2724098)]
theorem ready152 : Ready board152 :=
  NetStamp.Rows.certify (p := ⟨spec152,pool152,layout152⟩) works152 board152 (by decide +kernel)

def board153 : Board := [(plane% 3585727213636621815566526400785025026),(plane% 2202831963278381289255528874828627968),(plane% 295147905179352825856),(plane% 10911936366764598724112419284582528),(plane% 10633823966279326983230737957228220688)]
theorem ready153 : Ready board153 :=
  NetStamp.Rows.certify (p := ⟨spec153,pool153,layout153⟩) works153 board153 (by decide +kernel)

def board154 : Board := [(plane% 1339906684441851255161748186989056),(plane% 9520609612261228544),(plane% 1431405949355585000599224320),(plane% 119035709681466780384177618946),(plane% 16384),(plane% 4556)]
theorem ready154 : Ready board154 :=
  NetStamp.Rows.certify (p := ⟨spec154,pool154,layout154⟩) works154 board154 (by decide +kernel)

def board155 : Board := [(plane% 3117974344016266839630187193006292992),(plane% 316912650057057350374175801344),(plane% 618970019642690137449562112),(plane% 176956581299293758685588561223221258),(plane% 162259276829213939852330313712256),(plane% 563947828674560)]
theorem ready155 : Ready board155 :=
  NetStamp.Rows.certify (p := ⟨spec155,pool155,layout155⟩) works155 board155 (by decide +kernel)

def board156 : Board := [(plane% 3130265562383462288288052059777794114),(plane% 792436405426485911426963603456),(plane% 1882774860219046428672),(plane% 1237940039286261122261947266),(plane% 8)]
theorem ready156 : Ready board156 :=
  NetStamp.Rows.certify (p := ⟨spec156,pool156,layout156⟩) works156 board156 (by decide +kernel)

def board157 : Board := [(plane% 20769188053110539607500351879512064),(plane% 3128945314186844940848776083241730122),(plane% 18014398509481984),(plane% 1209450688229113090048),(plane% 8400896),(plane% 1073742496)]
theorem ready157 : Ready board157 :=
  NetStamp.Rows.certify (p := ⟨spec157,pool157,layout157⟩) works157 board157 (by decide +kernel)

def board158 : Board := [(plane% 458261683805723202173414015923945504),(plane% 510319962132120546906376),(plane% 576460752303423488),(plane% 16384),(plane% 10647375319712772454894075418503021250)]
theorem ready158 : Ready board158 :=
  NetStamp.Rows.certify (p := ⟨spec158,pool158,layout158⟩) works158 board158 (by decide +kernel)

def board159 : Board := [(plane% 1834290418530247943965729538179072),(plane% 2953127713083824850617910539066310656),(plane% 12685514250397941762),(plane% 18890043290687610290688),(plane% 4112)]
theorem ready159 : Ready board159 :=
  NetStamp.Rows.certify (p := ⟨spec159,pool159,layout159⟩) works159 board159 (by decide +kernel)

end Cube5.Network.Batch7

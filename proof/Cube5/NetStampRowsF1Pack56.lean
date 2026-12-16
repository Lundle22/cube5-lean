import Cube5.NetStampRowsExpand
import Cube5.NetworkF1Pack56

noncomputable section
namespace Cube5.Network.F1.Batch56
open Cube5.NetStamp.Rows
set_option maxHeartbeats 80000000
set_option maxRecDepth 25000

def board1400 : Board := [(plane% 25040176764627639790822370690980545544),(plane% 166320829352344758116549222784303104),(plane% 67108864),(plane% 9671436532876153186158594)]
theorem ready1400 : Ready board1400 :=
  NetStamp.Rows.certify (p := ⟨spec1400,pool1400,layout1400⟩) works1400 board1400 (by decide +kernel)

def board1401 : Board := [(plane% 665263055425786176132643723468079648),(plane% 154742504910672534362390528),(plane% 2951820764077049543713533806929510400),(plane% 1290245215729813130088012571501134368),(plane% 4)]
theorem ready1401 : Ready board1401 :=
  NetStamp.Rows.certify (p := ⟨spec1401,pool1401,layout1401⟩) works1401 board1401 (by decide +kernel)

def board1402 : Board := [(plane% 1237940039285381375487213570),(plane% 14915481990873665357380538590312797136),(plane% 28346881033768546598912),(plane% 576460752303423488),(plane% 1125899906842624),(plane% 8)]
theorem ready1402 : Ready board1402 :=
  NetStamp.Rows.certify (p := ⟨spec1402,pool1402,layout1402⟩) works1402 board1402 (by decide +kernel)

def board1403 : Board := [(plane% 4835703278458516698824704),(plane% 594924361453728269453858007374889026),(plane% 9556638409280192512),(plane% 914931817906176),(plane% 1024)]
theorem ready1403 : Ready board1403 :=
  NetStamp.Rows.certify (p := ⟨spec1403,pool1403,layout1403⟩) works1403 board1403 (by decide +kernel)

def board1404 : Board := [(plane% 527342649694943431022628533436416),(plane% 10367079176624022749184),(plane% 4194944),(plane% 8192),(plane% 916521525172229534828615243500524160),(plane% 644542011936747895853879918608),(plane% 916521525172229534828615243500519428)]
theorem ready1404 : Ready board1404 :=
  NetStamp.Rows.certify (p := ⟨spec1404,pool1404,layout1404⟩) works1404 board1404 (by decide +kernel)

def board1405 : Board := [(plane% 2951877809591999816428599080795504640),(plane% 3004314809260256231021358606761066562),(plane% 19599665578316398592),(plane% 10376330696158549147648),(plane% 4194304)]
theorem ready1405 : Ready board1405 :=
  NetStamp.Rows.certify (p := ⟨spec1405,pool1405,layout1405⟩) works1405 board1405 (by decide +kernel)

def board1406 : Board := [(plane% 4625565769389592655850414040167120928),(plane% 13015331639700490289154),(plane% 4194304),(plane% 281474985107464)]
theorem ready1406 : Ready board1406 :=
  NetStamp.Rows.certify (p := ⟨spec1406,pool1406,layout1406⟩) works1406 board1406 (by decide +kernel)

def board1407 : Board := [(plane% 158456325028528675187087900672),(plane% 1180591620717411303424),(plane% 12980742146337099047285360603170818),(plane% 22099227360849356800891887262416634532),(plane% 10384593717069655257061267536347136),(plane% 8388616)]
theorem ready1407 : Ready board1407 :=
  NetStamp.Rows.certify (p := ⟨spec1407,pool1407,layout1407⟩) works1407 board1407 (by decide +kernel)

def board1408 : Board := [(plane% 618970019642690137449562112),(plane% 20574842466348259550971818606714262532),(plane% 18014398509481984),(plane% 81129640834819504377725984964674),(plane% 17179869184),(plane% 264)]
theorem ready1408 : Ready board1408 :=
  NetStamp.Rows.certify (p := ⟨spec1408,pool1408,layout1408⟩) works1408 board1408 (by decide +kernel)

def board1409 : Board := [(plane% 1237940039285416559856615424),(plane% 9444732965739290427392),(plane% 1217579206666193979029579309777440),(plane% 20231825274100163157909926841310773250),(plane% 917504),(plane% 4)]
theorem ready1409 : Ready board1409 :=
  NetStamp.Rows.certify (p := ⟨spec1409,pool1409,layout1409⟩) works1409 board1409 (by decide +kernel)

def board1410 : Board := [(plane% 582031631890820840367487960309825538),(plane% 1370767293228311298262355480486608904),(plane% 4870084550647397482496),(plane% 5070602400912922109586440196100)]
theorem ready1410 : Ready board1410 :=
  NetStamp.Rows.certify (p := ⟨spec1410,pool1410,layout1410⟩) works1410 board1410 (by decide +kernel)

def board1411 : Board := [(plane% 19807041218861912349277683712),(plane% 140737488355328),(plane% 1237940039285381409844264960),(plane% 4294967296),(plane% 11914779827595050396262907816643992922)]
theorem ready1411 : Ready board1411 :=
  NetStamp.Rows.certify (p := ⟨spec1411,pool1411,layout1411⟩) works1411 board1411 (by decide +kernel)

def board1412 : Board := [(plane% 34207379404480496339892781500923379712),(plane% 4951760304715473689273827328),(plane% 590295810358705651712),(plane% 2661620126698581772369444706436775936),(plane% 36893489246931550208)]
theorem ready1412 : Ready board1412 :=
  NetStamp.Rows.certify (p := ⟨spec1412,pool1412,layout1412⟩) works1412 board1412 (by decide +kernel)

def board1413 : Board := [(plane% 35195984265636629825843222350928412800),(plane% 3578704379096671977472),(plane% 567907626100529976206650289782978),(plane% 18014398517875512)]
theorem ready1413 : Ready board1413 :=
  NetStamp.Rows.certify (p := ⟨spec1413,pool1413,layout1413⟩) works1413 board1413 (by decide +kernel)

def board1414 : Board := [(plane% 302231454903657293676544),(plane% 2951820764077080805197688498137636864),(plane% 36063982464794624),(plane% 12384898975268864),(plane% 725314)]
theorem ready1414 : Ready board1414 :=
  NetStamp.Rows.certify (p := ⟨spec1414,pool1414,layout1414⟩) works1414 board1414 (by decide +kernel)

def board1415 : Board := [(plane% 226673593429542851051520),(plane% 649047252929433199569983320524834),(plane% 637273309768501041463545212662981216),(plane% 8)]
theorem ready1415 : Ready board1415 :=
  NetStamp.Rows.certify (p := ⟨spec1415,pool1415,layout1415⟩) works1415 board1415 (by decide +kernel)

def board1416 : Board := [(plane% 295192724672746867808931288623087616),(plane% 1267650609709906520879220654080),(plane% 8388616),(plane% 10384593717163025778299281093528578),(plane% 4)]
theorem ready1416 : Ready board1416 :=
  NetStamp.Rows.certify (p := ⟨spec1416,pool1416,layout1416⟩) works1416 board1416 (by decide +kernel)

def board1417 : Board := [(plane% 10709112270728081983844148679016448),(plane% 2953159403110890517067567681748618242),(plane% 10058300598125577690717093888),(plane% 5316911988091423648757453169927127040),(plane% 563087560146944),(plane% 557056),(plane% 15762598695796744)]
theorem ready1417 : Ready board1417 :=
  NetStamp.Rows.certify (p := ⟨spec1417,pool1417,layout1417⟩) works1417 board1417 (by decide +kernel)

def board1418 : Board := [(plane% 302231454903657293676544),(plane% 1237950406364557998433501184),(plane% 638615118083618027035815045277266794),(plane% 4869945682467355754496)]
theorem ready1418 : Ready board1418 :=
  NetStamp.Rows.certify (p := ⟨spec1418,pool1418,layout1418⟩) works1418 board1418 (by decide +kernel)

def board1419 : Board := [(plane% 162259276829213363391578010288128),(plane% 1953608032593263277379846922614521856),(plane% 140737488355328),(plane% 18014398509482000),(plane% 18622578965155101404614485865262023238)]
theorem ready1419 : Ready board1419 :=
  NetStamp.Rows.certify (p := ⟨spec1419,pool1419,layout1419⟩) works1419 board1419 (by decide +kernel)

def board1420 : Board := [(plane% 31432071309980358542360576),(plane% 10939440068131319916992972187870269760),(plane% 9007199254740992),(plane% 563087828582400),(plane% 2251799882893314)]
theorem ready1420 : Ready board1420 :=
  NetStamp.Rows.certify (p := ⟨spec1420,pool1420,layout1420⟩) works1420 board1420 (by decide +kernel)

def board1421 : Board := [(plane% 3242589388154999854017365326344224770),(plane% 1373241261929317203284109354739962416),(plane% 281474976710656),(plane% 9007199523176448),(plane% 664614017699498601911477176531320832)]
theorem ready1421 : Ready board1421 :=
  NetStamp.Rows.certify (p := ⟨spec1421,pool1421,layout1421⟩) works1421 board1421 (by decide +kernel)

def board1422 : Board := [(plane% 550749185635434705943398163335610368),(plane% 140737488355328),(plane% 549755813888),(plane% 9940979389519793658714413196840378690),(plane% 12560)]
theorem ready1422 : Ready board1422 :=
  NetStamp.Rows.certify (p := ⟨spec1422,pool1422,layout1422⟩) works1422 board1422 (by decide +kernel)

def board1423 : Board := [(plane% 5070602589807576920772621369344),(plane% 4951760157141521099596496896),(plane% 595734934898404914627689929660535720),(plane% 792787560906063204768377573834)]
theorem ready1423 : Ready board1423 :=
  NetStamp.Rows.certify (p := ⟨spec1423,pool1423,layout1423⟩) works1423 board1423 (by decide +kernel)

def board1424 : Board := [(plane% 1330566634818756883151787578865221632),(plane% 154780283842535491524100096),(plane% 72057594037927936),(plane% 550718136666672295469278735871516672),(plane% 4362240),(plane% 1024),(plane% 675333251367998211350145072603070472)]
theorem ready1424 : Ready board1424 :=
  NetStamp.Rows.certify (p := ⟨spec1424,pool1424,layout1424⟩) works1424 board1424 (by decide +kernel)

end Cube5.Network.F1.Batch56

import Cube5.NetStampRowsExpand
import Cube5.NetworkF1Pack50

noncomputable section
namespace Cube5.Network.F1.Batch50
open Cube5.NetStamp.Rows
set_option maxHeartbeats 80000000
set_option maxRecDepth 25000

def board1250 : Board := [(plane% 162259276829213363391578010288128),(plane% 18889465931478580854784),(plane% 3253308255548926844188193209606312194),(plane% 281474976710656),(plane% 17592186044416),(plane% 39652766883359872493765525504),(plane% 8192)]
theorem ready1250 : Ready board1250 :=
  NetStamp.Rows.certify (p := ⟨spec1250,pool1250,layout1250⟩) works1250 board1250 (by decide +kernel)

def board1251 : Board := [(plane% 30180228105384438806776005475876995136),(plane% 4835703278458516698824704),(plane% 4869944939058948997120),(plane% 1024),(plane% 384635696193306720152174108760441170)]
theorem ready1251 : Ready board1251 :=
  NetStamp.Rows.certify (p := ⟨spec1251,pool1251,layout1251⟩) works1251 board1251 (by decide +kernel)

def board1252 : Board := [(plane% 10384633447698929868589183988146184),(plane% 9444732965739290427392),(plane% 590295810358705651712),(plane% 3167225675072340775226864775987746),(plane% 4869944939058953195520),(plane% 1048576)]
theorem ready1252 : Ready board1252 :=
  NetStamp.Rows.certify (p := ⟨spec1252,pool1252,layout1252⟩) works1252 board1252 (by decide +kernel)

def board1253 : Board := [(plane% 2361183241434822606848),(plane% 2251799813685248),(plane% 590295828501189263360),(plane% 1298074214633719589269209117360128),(plane% 1278540362615428172092892870139445864),(plane% 6520834)]
theorem ready1253 : Ready board1253 :=
  NetStamp.Rows.certify (p := ⟨spec1253,pool1253,layout1253⟩) works1253 board1253 (by decide +kernel)

def board1254 : Board := [(plane% 34446711530775114675599409286713212928),(plane% 343597383680),(plane% 106526384986871477834053868549309026),(plane% 4112),(plane% 8)]
theorem ready1254 : Ready board1254 :=
  NetStamp.Rows.certify (p := ⟨spec1254,pool1254,layout1254⟩) works1254 board1254 (by decide +kernel)

def board1255 : Board := [(plane% 305655912884191029838786869592096832),(plane% 1180591620717411303424),(plane% 590295810358705651712),(plane% 35184372088832),(plane% 5070602552028645620903355351040),(plane% 2123778),(plane% 6646145049527131393164093116866302852)]
theorem ready1255 : Ready board1255 :=
  NetStamp.Rows.certify (p := ⟨spec1255,pool1255,layout1255⟩) works1255 board1255 (by decide +kernel)

def board1256 : Board := [(plane% 10384593717069655257060992658440192),(plane% 140737488355328),(plane% 567908923245468613064825648447824),(plane% 8396808),(plane% 584135931886368601561980773958713346),(plane% 1024),(plane% 4)]
theorem ready1256 : Ready board1256 :=
  NetStamp.Rows.certify (p := ⟨spec1256,pool1256,layout1256⟩) works1256 board1256 (by decide +kernel)

def board1257 : Board := [(plane% 15217243532413024851367871894903587816),(plane% 2251799813685248),(plane% 39614082437724669260958007296),(plane% 549755813888),(plane% 118842244951988197476475179010),(plane% 4)]
theorem ready1257 : Ready board1257 :=
  NetStamp.Rows.certify (p := ⟨spec1257,pool1257,layout1257⟩) works1257 board1257 (by decide +kernel)

def board1258 : Board := [(plane% 1057810110177199641329664),(plane% 713053462628379821194176626690),(plane% 14407204023820191650404338968717722152),(plane% 5120),(plane% 603979792)]
theorem ready1258 : Ready board1258 :=
  NetStamp.Rows.certify (p := ⟨spec1258,pool1258,layout1258⟩) works1258 board1258 (by decide +kernel)

def board1259 : Board := [(plane% 2661133269637516828537400787369721922),(plane% 9444732965739290427392),(plane% 1237940039285416559865798656),(plane% 10709122498241228431912078921504000)]
theorem ready1259 : Ready board1259 :=
  NetStamp.Rows.certify (p := ⟨spec1259,pool1259,layout1259⟩) works1259 board1259 (by decide +kernel)

def board1260 : Board := [(plane% 2744128889813027654133703577176115202),(plane% 1173783608582529470774675326424317952),(plane% 4869944939058948997120),(plane% 1277437912566133995881467922),(plane% 162259276829213364095407219540864)]
theorem ready1260 : Ready board1260 :=
  NetStamp.Rows.certify (p := ⟨spec1260,pool1260,layout1260⟩) works1260 board1260 (by decide +kernel)

def board1261 : Board := [(plane% 1237940076178904707275685888),(plane% 19204034449844718432752332417173293058),(plane% 20572489259630852359108958523532247680),(plane% 9007199254740992),(plane% 20480),(plane% 9223372036854789128)]
theorem ready1261 : Ready board1261 :=
  NetStamp.Rows.certify (p := ⟨spec1261,pool1261,layout1261⟩) works1261 board1261 (by decide +kernel)

def board1262 : Board := [(plane% 551600500744028103220996297839379042),(plane% 633980533745139591725816217600),(plane% 879746774728704),(plane% 34645600867801799865634145371844247552),(plane% 4194304),(plane% 524288)]
theorem ready1262 : Ready board1262 :=
  NetStamp.Rows.certify (p := ⟨spec1262,pool1262,layout1262⟩) works1262 board1262 (by decide +kernel)

def board1263 : Board := [(plane% 2672004641185071061650810884419747840),(plane% 166153698936699347962990576540553218),(plane% 549755813888),(plane% 31032046207996013358540621803042734082),(plane% 1024),(plane% 256)]
theorem ready1263 : Ready board1263 :=
  NetStamp.Rows.certify (p := ⟨spec1263,pool1263,layout1263⟩) works1263 board1263 (by decide +kernel)

def board1264 : Board := [(plane% 37778931862957161709568),(plane% 9444732965739290427392),(plane% 22545520867229541956638991910171419074),(plane% 319755573543305224),(plane% 2321605607909490696)]
theorem ready1264 : Ready board1264 :=
  NetStamp.Rows.certify (p := ⟨spec1264,pool1264,layout1264⟩) works1264 board1264 (by decide +kernel)

def board1265 : Board := [(plane% 19342813113834066795299328),(plane% 334513554270224417554432),(plane% 3253542523168765279663882394957582690),(plane% 643728853300793650086543130632)]
theorem ready1265 : Ready board1265 :=
  NetStamp.Rows.certify (p := ⟨spec1265,pool1265,layout1265⟩) works1265 board1265 (by decide +kernel)

def board1266 : Board := [(plane% 28848401346019502304115437605146853376),(plane% 13295444013749746241839896384667388608),(plane% 674832101694374785311547359232),(plane% 1180591620717411303424),(plane% 10644208559996396638487518299547512840)]
theorem ready1266 : Ready board1266 :=
  NetStamp.Rows.certify (p := ⟨spec1266,pool1266,layout1266⟩) works1266 board1266 (by decide +kernel)

def board1267 : Board := [(plane% 39972907902775987269266626085913437066),(plane% 154742504910672534362390528),(plane% 1869835501054917729975145040296579136),(plane% 39972907665091499726473965149003723656),(plane% 137438953472)]
theorem ready1267 : Ready board1267 :=
  NetStamp.Rows.certify (p := ⟨spec1267,pool1267,layout1267⟩) works1267 board1267 (by decide +kernel)

def board1268 : Board := [(plane% 10384593717069655257060992658440192),(plane% 1267650864680752442197103607808),(plane% 147573952589676412928),(plane% 36893488147419103232),(plane% 2661054675300299618386525371414611970),(plane% 581537248155901284691234743680532488)]
theorem ready1268 : Ready board1268 :=
  NetStamp.Rows.certify (p := ⟨spec1268,pool1268,layout1268⟩) works1268 board1268 (by decide +kernel)

def board1269 : Board := [(plane% 1249327978455477330415032315672592458),(plane% 576460752303423488),(plane% 590295810358710534144),(plane% 15795536030772760315071818121418711106),(plane% 544)]
theorem ready1269 : Ready board1269 :=
  NetStamp.Rows.certify (p := ⟨spec1269,pool1269,layout1269⟩) works1269 board1269 (by decide +kernel)

def board1270 : Board := [(plane% 590295810358705651712),(plane% 2882637467336845311180610971107392),(plane% 15244910006746075542523634472574550024),(plane% 4194304),(plane% 2186018)]
theorem ready1270 : Ready board1270 :=
  NetStamp.Rows.certify (p := ⟨spec1270,pool1270,layout1270⟩) works1270 board1270 (by decide +kernel)

def board1271 : Board := [(plane% 79228164875447579028368654336),(plane% 35881692010407554562395157794866069504),(plane% 4835703278458516698824704),(plane% 4869945854024858206208),(plane% 67737858)]
theorem ready1271 : Ready board1271 :=
  NetStamp.Rows.certify (p := ⟨spec1271,pool1271,layout1271⟩) works1271 board1271 (by decide +kernel)

def board1272 : Board := [(plane% 1704264962401729301136547344984080384),(plane% 96138621910583044407557116026440288),(plane% 39614082437723789514183278592),(plane% 10633823976182847297514351902503796746)]
theorem ready1272 : Ready board1272 :=
  NetStamp.Rows.certify (p := ⟨spec1272,pool1272,layout1272⟩) works1272 board1272 (by decide +kernel)

def board1273 : Board := [(plane% 3253464009217789023340510836336633858),(plane% 2951824013748232811561883275767613442),(plane% 4722515101657348440064),(plane% 2951824013592282184382981926090745858)]
theorem ready1273 : Ready board1273 :=
  NetStamp.Rows.certify (p := ⟨spec1273,pool1273,layout1273⟩) works1273 board1273 (by decide +kernel)

def board1274 : Board := [(plane% 20769187434139310514121985316880384),(plane% 9458279793418420879360),(plane% 281474976710656),(plane% 12552),(plane% 15258175327655417446959563322856145618)]
theorem ready1274 : Ready board1274 :=
  NetStamp.Rows.certify (p := ⟨spec1274,pool1274,layout1274⟩) works1274 board1274 (by decide +kernel)

end Cube5.Network.F1.Batch50

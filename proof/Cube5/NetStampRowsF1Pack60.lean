import Cube5.NetStampRowsExpand
import Cube5.NetworkF1Pack60

noncomputable section
namespace Cube5.Network.F1.Batch60
open Cube5.NetStamp.Rows
set_option maxHeartbeats 80000000
set_option maxRecDepth 25000

def board1500 : Board := [(plane% 40564819207303376876691521536000),(plane% 37169462957836667222886293058395672896),(plane% 12682136550675316736),(plane% 9445030203314696880128)]
theorem ready1500 : Ready board1500 :=
  NetStamp.Rows.certify (p := ⟨spec1500,pool1500,layout1500⟩) works1500 board1500 (by decide +kernel)

def board1501 : Board := [(plane% 1623201241975383720066705172748861440),(plane% 79228162514264337593546047490),(plane% 9671406556917033397649408),(plane% 653651689038081216290371813376)]
theorem ready1501 : Ready board1501 :=
  NetStamp.Rows.certify (p := ⟨spec1501,pool1501,layout1501⟩) works1501 board1501 (by decide +kernel)

def board1502 : Board := [(plane% 324518553658426726783156020576256),(plane% 4722515101657348440064),(plane% 258254417031933722624),(plane% 3574896387101229413133602600933759234),(plane% 162259276829213364112999539802784)]
theorem ready1502 : Ready board1502 :=
  NetStamp.Rows.certify (p := ⟨spec1502,pool1502,layout1502⟩) works1502 board1502 (by decide +kernel)

def board1503 : Board := [(plane% 5070602400912917605986812821504),(plane% 2680448603827875671985353796878402),(plane% 137438953472),(plane% 592246449558925562154397426361407504),(plane% 604462909807315124228376)]
theorem ready1503 : Ready board1503 :=
  NetStamp.Rows.certify (p := ⟨spec1503,pool1503,layout1503⟩) works1503 board1503 (by decide +kernel)

def board1504 : Board := [(plane% 293367309046436197710884047396306944),(plane% 79228162514264337593543950336),(plane% 5316911988091423648756749340717875200),(plane% 343269651240523463152106174981087946),(plane% 549755813888),(plane% 524288)]
theorem ready1504 : Ready board1504 :=
  NetStamp.Rows.certify (p := ⟨spec1504,pool1504,layout1504⟩) works1504 board1504 (by decide +kernel)

def board1505 : Board := [(plane% 38685638909804684265914368),(plane% 19947276627123731987169792),(plane% 5070607236616196064503515840512),(plane% 9671406556917033397649840),(plane% 4)]
theorem ready1505 : Ready board1505 :=
  NetStamp.Rows.certify (p := ⟨spec1505,pool1505,layout1505⟩) works1505 board1505 (by decide +kernel)

def board1506 : Board := [(plane% 938429072759553228794056535739204146),(plane% 4194304),(plane% 2097152),(plane% 1371294387980248663720674584052105216),(plane% 24576)]
theorem ready1506 : Ready board1506 :=
  NetStamp.Rows.certify (p := ⟨spec1506,pool1506,layout1506⟩) works1506 board1506 (by decide +kernel)

def board1507 : Board := [(plane% 13886797948151396514410321020029239296),(plane% 664632953249682287885900145143841282),(plane% 1048576),(plane% 24576),(plane% 17408),(plane% 256)]
theorem ready1507 : Ready board1507 :=
  NetStamp.Rows.certify (p := ⟨spec1507,pool1507,layout1507⟩) works1507 board1507 (by decide +kernel)

def board1508 : Board := [(plane% 1080876736811434420236338626560),(plane% 2361183311803569733634),(plane% 9444733387951755493376),(plane% 137438953472),(plane% 268435456),(plane% 20480)]
theorem ready1508 : Ready board1508 :=
  NetStamp.Rows.certify (p := ⟨spec1508,pool1508,layout1508⟩) works1508 board1508 (by decide +kernel)

def board1509 : Board := [(plane% 4722366482869645213696),(plane% 36028797018963968),(plane% 35184372088832),(plane% 4584078189679461633493550121233679810),(plane% 134217728),(plane% 590295827950892253184),(plane% 9007199254749192)]
theorem ready1509 : Ready board1509 :=
  NetStamp.Rows.certify (p := ⟨spec1509,pool1509,layout1509⟩) works1509 board1509 (by decide +kernel)

def board1510 : Board := [(plane% 125913200065872102696684866366341120),(plane% 426295685049550809006552124548448288),(plane% 688727247609999316199231413289587658),(plane% 18014398509481984)]
theorem ready1510 : Ready board1510 :=
  NetStamp.Rows.certify (p := ⟨spec1510,pool1510,layout1510⟩) works1510 board1510 (by decide +kernel)

def board1511 : Board := [(plane% 590296390900879196160),(plane% 9007199254740992),(plane% 3574897101547411786432407750406307840),(plane% 1215565383664710585514262208969081568),(plane% 872305883530091715897578292473336610),(plane% 8396808)]
theorem ready1511 : Ready board1511 :=
  NetStamp.Rows.certify (p := ⟨spec1511,pool1511,layout1511⟩) works1511 board1511 (by decide +kernel)

def board1512 : Board := [(plane% 633825300114114700748351602688),(plane% 486777831092250851926500580524032),(plane% 293367307808418217470777170953076736),(plane% 405648194566442911434117767764818),(plane% 1703763299831514600058032719140688)]
theorem ready1512 : Ready board1512 :=
  NetStamp.Rows.certify (p := ⟨spec1512,pool1512,layout1512⟩) works1512 board1512 (by decide +kernel)

def board1513 : Board := [(plane% 20769187434139310514121985316880384),(plane% 595752681989282789850951561221532266),(plane% 1057810092162800527867904),(plane% 4194304),(plane% 674832102874966406028959711232),(plane% 4)]
theorem ready1513 : Ready board1513 :=
  NetStamp.Rows.certify (p := ⟨spec1513,pool1513,layout1513⟩) works1513 board1513 (by decide +kernel)

def board1514 : Board := [(plane% 35341937238276281480188525275603828738),(plane% 38685626227668133590597632),(plane% 9671406556917033397649408),(plane% 9007199254740992),(plane% 9480)]
theorem ready1514 : Ready board1514 :=
  NetStamp.Rows.certify (p := ⟨spec1514,pool1514,layout1514⟩) works1514 board1514 (by decide +kernel)

def board1515 : Board := [(plane% 1298074910974981311002037937896234),(plane% 19342813113834066795298816),(plane% 453347182355485940514816),(plane% 4870084550647397482496),(plane% 1180591620717411303424),(plane% 20769197492402148155170681141362688)]
theorem ready1515 : Ready board1515 :=
  NetStamp.Rows.certify (p := ⟨spec1515,pool1515,layout1515⟩) works1515 board1515 (by decide +kernel)

def board1516 : Board := [(plane% 396140812571321687967719751680),(plane% 38685626227668133590597632),(plane% 18890060406629393760256),(plane% 36028797018964640),(plane% 137438953472),(plane% 478150664),(plane% 4100)]
theorem ready1516 : Ready board1516 :=
  NetStamp.Rows.certify (p := ⟨spec1516,pool1516,layout1516⟩) works1516 board1516 (by decide +kernel)

def board1517 : Board := [(plane% 5316912854804236302310416320580028418),(plane% 49576750598001262592),(plane% 2251799813685248),(plane% 8413184),(plane% 38685626227668133598995456)]
theorem ready1517 : Ready board1517 :=
  NetStamp.Rows.certify (p := ⟨spec1517,pool1517,layout1517⟩) works1517 board1517 (by decide +kernel)

def board1518 : Board := [(plane% 151115727451828646838272),(plane% 1371374842943723089003179000339628650),(plane% 3252984768043669581725126949045567488),(plane% 1371374842943723851223905133906231906),(plane% 4096)]
theorem ready1518 : Ready board1518 :=
  NetStamp.Rows.certify (p := ⟨spec1518,pool1518,layout1518⟩) works1518 board1518 (by decide +kernel)

def board1519 : Board := [(plane% 17280460864239195813674878491636531208),(plane% 417982432413329638419233862234144770),(plane% 3076435888681887731087560509885513728),(plane% 5070602552176367629192839299072),(plane% 373845373814507626183748965099372544)]
theorem ready1519 : Ready board1519 :=
  NetStamp.Rows.certify (p := ⟨spec1519,pool1519,layout1519⟩) works1519 board1519 (by decide +kernel)

def board1520 : Board := [(plane% 20769187434139310514121985316880384),(plane% 324518553658426726783156020576256),(plane% 4951760157141521099596496896),(plane% 1180591620717411303424),(plane% 880056012374016),(plane% 872305872233851632492416642375851826),(plane% 8388608)]
theorem ready1520 : Ready board1520 :=
  NetStamp.Rows.certify (p := ⟨spec1520,pool1520,layout1520⟩) works1520 board1520 (by decide +kernel)

def board1521 : Board := [(plane% 3574896387101228822243246722668593152),(plane% 162259281674362383622150530531328),(plane% 8411719801211182907392),(plane% 5120),(plane% 4)]
theorem ready1521 : Ready board1521 :=
  NetStamp.Rows.certify (p := ⟨spec1521,pool1521,layout1521⟩) works1521 board1521 (by decide +kernel)

def board1522 : Board := [(plane% 2744128889755031202420328608571589122),(plane% 9913493952295434773378105344),(plane% 384554495998729632756274811131174920),(plane% 1024)]
theorem ready1522 : Ready board1522 :=
  NetStamp.Rows.certify (p := ⟨spec1522,pool1522,layout1522⟩) works1522 board1522 (by decide +kernel)

def board1523 : Board := [(plane% 293367307808418217473027835821031424),(plane% 36917565444022492517361346696308621312),(plane% 524288),(plane% 4),(plane% 415568252744329464905738)]
theorem ready1523 : Ready board1523 :=
  NetStamp.Rows.certify (p := ⟨spec1523,pool1523,layout1523⟩) works1523 board1523 (by decide +kernel)

def board1524 : Board := [(plane% 6646139978924579364519070485779054592),(plane% 162259276829213363391578010288128),(plane% 294665382023068465344988189351248450),(plane% 590872851877460443136)]
theorem ready1524 : Ready board1524 :=
  NetStamp.Rows.certify (p := ⟨spec1524,pool1524,layout1524⟩) works1524 board1524 (by decide +kernel)

end Cube5.Network.F1.Batch60

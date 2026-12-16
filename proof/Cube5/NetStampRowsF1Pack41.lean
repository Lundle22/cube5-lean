import Cube5.NetStampRowsExpand
import Cube5.NetworkF1Pack41

noncomputable section
namespace Cube5.Network.F1.Batch41
open Cube5.NetStamp.Rows
set_option maxHeartbeats 80000000
set_option maxRecDepth 25000

def board1025 : Board := [(plane% 595126462593978961140878115306017138),(plane% 764640936458821554305353024000),(plane% 140737488355328),(plane% 9474708924859076845576)]
theorem ready1025 : Ready board1025 :=
  NetStamp.Rows.certify (p := ⟨spec1025,pool1025,layout1025⟩) works1025 board1025 (by decide +kernel)

def board1026 : Board := [(plane% 11829188058699484644594160938906550784),(plane% 5070602400912917605986812821504),(plane% 843191952829469234917934923784),(plane% 1125899906842624),(plane% 86240805637144754425968158962614338),(plane% 1024)]
theorem ready1026 : Ready board1026 :=
  NetStamp.Rows.certify (p := ⟨spec1026,pool1026,layout1026⟩) works1026 board1026 (by decide +kernel)

def board1027 : Board := [(plane% 18889465931478580854784),(plane% 4957809508754731088834724000),(plane% 1237940076178868422318227456),(plane% 1195404667123542622527541805514138112),(plane% 16384)]
theorem ready1027 : Ready board1027 :=
  NetStamp.Rows.certify (p := ⟨spec1027,pool1027,layout1027⟩) works1027 board1027 (by decide +kernel)

def board1028 : Board := [(plane% 162259276829213363391578010288128),(plane% 3253298500851269836034703621844179202),(plane% 1217521137661849370624),(plane% 3253298500425727945224511143133847560),(plane% 664614652298549130359577757788832432)]
theorem ready1028 : Ready board1028 :=
  NetStamp.Rows.certify (p := ⟨spec1028,pool1028,layout1028⟩) works1028 board1028 (by decide +kernel)

def board1029 : Board := [(plane% 638615286294312133954422293383086952),(plane% 29975959119778021376),(plane% 2719746),(plane% 158461324834061136045970296848),(plane% 624642)]
theorem ready1029 : Ready board1029 :=
  NetStamp.Rows.certify (p := ⟨spec1029,pool1029,layout1029⟩) works1029 board1029 (by decide +kernel)

def board1030 : Board := [(plane% 4869944939058948997120),(plane% 79228162514265287710138695680),(plane% 4325376),(plane% 26577136555040666468692196465904034754),(plane% 131076)]
theorem ready1030 : Ready board1030 :=
  NetStamp.Rows.certify (p := ⟨spec1030,pool1030,layout1030⟩) works1030 board1030 (by decide +kernel)

def board1031 : Board := [(plane% 550718126763151981186799486934720794),(plane% 539999517171185006675587100146663424),(plane% 1276635823913432698673201152),(plane% 77371252455336885658602560)]
theorem ready1031 : Ready board1031 :=
  NetStamp.Rows.certify (p := ⟨spec1031,pool1031,layout1031⟩) works1031 board1031 (by decide +kernel)

def board1032 : Board := [(plane% 2964122124732244788545067519188142154),(plane% 158456325028528675187087900672),(plane% 9444732965739290427392),(plane% 342783507392495988681395637073064810),(plane% 4)]
theorem ready1032 : Ready board1032 :=
  NetStamp.Rows.certify (p := ⟨spec1032,pool1032,layout1032⟩) works1032 board1032 (by decide +kernel)

def board1033 : Board := [(plane% 33242747645927475359560248388539645952),(plane% 162259276829361085962955389927552),(plane% 20769187434139310514685725577839616),(plane% 544),(plane% 5316911983139663491615228241121378308)]
theorem ready1033 : Ready board1033 :=
  NetStamp.Rows.certify (p := ⟨spec1033,pool1033,layout1033⟩) works1033 board1033 (by decide +kernel)

def board1034 : Board := [(plane% 39614082437723824698555367424),(plane% 15216432315087786223095282288168009792),(plane% 549755813888),(plane% 1180591655901787164674),(plane% 384),(plane% 9032165760848058669350382469920)]
theorem ready1034 : Ready board1034 :=
  NetStamp.Rows.certify (p := ⟨spec1034,pool1034,layout1034⟩) works1034 board1034 (by decide +kernel)

def board1035 : Board := [(plane% 18889465931478580854784),(plane% 12682136550675316736),(plane% 492581211340802),(plane% 512),(plane% 4584636510539188484323943583490936984),(plane% 32)]
theorem ready1035 : Ready board1035 :=
  NetStamp.Rows.certify (p := ⟨spec1035,pool1035,layout1035⟩) works1035 board1035 (by decide +kernel)

def board1036 : Board := [(plane% 2672013593967435173520958954888235010),(plane% 11558053936110128682966935616993886208),(plane% 900719925474099200),(plane% 9223372036854801408)]
theorem ready1036 : Ready board1036 :=
  NetStamp.Rows.certify (p := ⟨spec1036,pool1036,layout1036⟩) works1036 board1036 (by decide +kernel)

def board1037 : Board := [(plane% 10384593717069655257060992658440192),(plane% 162259276829213363391578010288128),(plane% 5483065487564538132869725223252918272),(plane% 2596148429269787681895033476218880),(plane% 665405767363709328373054017618),(plane% 8192),(plane% 644380129508971115986364142448)]
theorem ready1037 : Ready board1037 :=
  NetStamp.Rows.certify (p := ⟨spec1037,pool1037,layout1037⟩) works1037 board1037 (by decide +kernel)

def board1038 : Board := [(plane% 11228354633087567028992084092221923336),(plane% 30697688844641138376704),(plane% 1125899906842624),(plane% 653787877213903134213915967488)]
theorem ready1038 : Ready board1038 :=
  NetStamp.Rows.certify (p := ⟨spec1038,pool1038,layout1038⟩) works1038 board1038 (by decide +kernel)

def board1039 : Board := [(plane% 304326148526510514525429617490168136),(plane% 634522245879098493587347736576),(plane% 19807041218862475454487461888),(plane% 2818050),(plane% 4096)]
theorem ready1039 : Ready board1039 :=
  NetStamp.Rows.certify (p := ⟨spec1039,pool1039,layout1039⟩) works1039 board1039 (by decide +kernel)

def board1040 : Board := [(plane% 5070602400912917605986812821504),(plane% 643883562933308415481906987008),(plane% 917008382228473643460105491135959874),(plane% 95694736682249093120),(plane% 351843720888320),(plane% 549755813888),(plane% 309485009821345068724789248)]
theorem ready1040 : Ready board1040 :=
  NetStamp.Rows.certify (p := ⟨spec1040,pool1040,layout1040⟩) works1040 board1040 (by decide +kernel)

def board1041 : Board := [(plane% 1173469231233682314625644572341960712),(plane% 9679818416329833029042208),(plane% 4194432),(plane% 2097154),(plane% 512),(plane% 634638652182934278421878935576)]
theorem ready1041 : Ready board1041 :=
  NetStamp.Rows.certify (p := ⟨spec1041,pool1041,layout1041⟩) works1041 board1041 (by decide +kernel)

def board1042 : Board := [(plane% 2661061013553300757227689845647736834),(plane% 634000178789708329449905192960),(plane% 590295810358705651712),(plane% 295147914112919175168),(plane% 703824914284544),(plane% 1024),(plane% 592490383324333067088949645637423552)]
theorem ready1042 : Ready board1042 :=
  NetStamp.Rows.certify (p := ⟨spec1042,pool1042,layout1042⟩) works1042 board1042 (by decide +kernel)

def board1043 : Board := [(plane% 293820018774374894067055977470464322),(plane% 10068236457205535424246710272),(plane% 21905508587530092544),(plane% 9007199254740992),(plane% 16384),(plane% 8192)]
theorem ready1043 : Ready board1043 :=
  NetStamp.Rows.certify (p := ⟨spec1043,pool1043,layout1043⟩) works1043 board1043 (by decide +kernel)

def board1044 : Board := [(plane% 15882506558771432679407113745998545506),(plane% 14622806037752231052350936170273026314),(plane% 14622806027848713053318913872782950404),(plane% 549755813888)]
theorem ready1044 : Ready board1044 :=
  NetStamp.Rows.certify (p := ⟨spec1044,pool1044,layout1044⟩) works1044 board1044 (by decide +kernel)

def board1045 : Board := [(plane% 802185145456926426930726338560),(plane% 4845296067262005794308224),(plane% 8399880),(plane% 2251799815782402),(plane% 512),(plane% 32),(plane% 906694365274059910945808)]
theorem ready1045 : Ready board1045 :=
  NetStamp.Rows.certify (p := ⟨spec1045,pool1045,layout1045⟩) works1045 board1045 (by decide +kernel)

def board1046 : Board := [(plane% 324518553658426726783156020576256),(plane% 9390271403961675904696748623844605954),(plane% 9390271403961668968725480508680568834),(plane% 141733920768),(plane% 623159289408687443488307196669303234)]
theorem ready1046 : Ready board1046 :=
  NetStamp.Rows.certify (p := ⟨spec1046,pool1046,layout1046⟩) works1046 board1046 (by decide +kernel)

def board1047 : Board := [(plane% 5316911983139663491615228241121378304),(plane% 39614081257132168796771975168),(plane% 11186032871232023156345756927742607360),(plane% 634599768217309826163025117188),(plane% 2097154),(plane% 11186032850187042445835614769312172034)]
theorem ready1047 : Ready board1047 :=
  NetStamp.Rows.certify (p := ⟨spec1047,pool1047,layout1047⟩) works1047 board1047 (by decide +kernel)

def board1048 : Board := [(plane% 1381678307019959092620134652105981952),(plane% 38685626227668133590597632),(plane% 5316911984377608437739740751305740546),(plane% 937939750052185537175069983101683296)]
theorem ready1048 : Ready board1048 :=
  NetStamp.Rows.certify (p := ⟨spec1048,pool1048,layout1048⟩) works1048 board1048 (by decide +kernel)

def board1049 : Board := [(plane% 19205339030865669394421369125277532424),(plane% 1180591620717411303424),(plane% 79228162514265252524692865024),(plane% 1677314)]
theorem ready1049 : Ready board1049 :=
  NetStamp.Rows.certify (p := ⟨spec1049,pool1049,layout1049⟩) works1049 board1049 (by decide +kernel)

end Cube5.Network.F1.Batch41

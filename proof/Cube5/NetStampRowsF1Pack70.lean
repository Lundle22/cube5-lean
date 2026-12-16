import Cube5.NetStampRowsExpand
import Cube5.NetworkF1Pack70

noncomputable section
namespace Cube5.Network.F1.Batch70
open Cube5.NetStamp.Rows
set_option maxHeartbeats 80000000
set_option maxRecDepth 25000

def board1750 : Board := [(plane% 288230376151711744),(plane% 9671406701032221473505280),(plane% 140737488355328),(plane% 1073741824),(plane% 2661620919773265336675167140345315522)]
theorem ready1750 : Ready board1750 :=
  NetStamp.Rows.certify (p := ⟨spec1750,pool1750,layout1750⟩) works1750 board1750 (by decide +kernel)

def board1751 : Board := [(plane% 154742504910672534362390528),(plane% 1135125356922952723813668063267299336),(plane% 1329230591127039371204556036922769690),(plane% 2555728042241168580179861016594)]
theorem ready1751 : Ready board1751 :=
  NetStamp.Rows.certify (p := ⟨spec1751,pool1751,layout1751⟩) works1751 board1751 (by decide +kernel)

def board1752 : Board := [(plane% 5106502662052193633958887424),(plane% 38685626227668133590597632),(plane% 158611223371533282419742343168),(plane% 293982119589896244460980466761072642),(plane% 2097152)]
theorem ready1752 : Ready board1752 :=
  NetStamp.Rows.certify (p := ⟨spec1752,pool1752,layout1752⟩) works1752 board1752 (by decide +kernel)

def board1753 : Board := [(plane% 9087007157695917867048343269374861326),(plane% 590295810358705651712),(plane% 9232228333028586857092784679465680898),(plane% 137438953472),(plane% 512)]
theorem ready1753 : Ready board1753 :=
  NetStamp.Rows.certify (p := ⟨spec1753,pool1753,layout1753⟩) works1753 board1753 (by decide +kernel)

def board1754 : Board := [(plane% 17279963955127713948469990514483830808),(plane% 36028797018963968),(plane% 19203723954675825008907821669281472522),(plane% 137640280066),(plane% 544)]
theorem ready1754 : Ready board1754 :=
  NetStamp.Rows.certify (p := ⟨spec1754,pool1754,layout1754⟩) works1754 board1754 (by decide +kernel)

def board1755 : Board := [(plane% 17592186044416),(plane% 2662190490247851221767646890253976482),(plane% 20532938095591017051928734221571239944),(plane% 5120)]
theorem ready1755 : Ready board1755 :=
  NetStamp.Rows.certify (p := ⟨spec1755,pool1755,layout1755⟩) works1755 board1755 (by decide +kernel)

def board1756 : Board := [(plane% 1329227995784915872903807060280344576),(plane% 486777830487640090174734030864384),(plane% 9444732965739290427392),(plane% 5316911983139668214130470635958173696),(plane% 290852963698290147155979717713695690)]
theorem ready1756 : Ready board1756 :=
  NetStamp.Rows.certify (p := ⟨spec1756,pool1756,layout1756⟩) works1756 board1756 (by decide +kernel)

def board1757 : Board := [(plane% 595672197528472898988761106168447626),(plane% 29975959119778021376),(plane% 549755813888),(plane% 4096),(plane% 1152921504606848000)]
theorem ready1757 : Ready board1757 :=
  NetStamp.Rows.certify (p := ⟨spec1757,pool1757,layout1757⟩) works1757 board1757 (by decide +kernel)

def board1758 : Board := [(plane% 39614081257132168796771975168),(plane% 1237940039285380274899124224),(plane% 36893488147419103232),(plane% 1259740539710973224609005366164488258),(plane% 4429185024)]
theorem ready1758 : Ready board1758 :=
  NetStamp.Rows.certify (p := ⟨spec1758,pool1758,layout1758⟩) works1758 board1758 (by decide +kernel)

def board1759 : Board := [(plane% 151115727451828646838272),(plane% 15259230755231082051017166985881976840),(plane% 168064),(plane% 4228)]
theorem ready1759 : Ready board1759 :=
  NetStamp.Rows.certify (p := ⟨spec1759,pool1759,layout1759⟩) works1759 board1759 (by decide +kernel)

def board1760 : Board := [(plane% 1298074214633706907132624082305024),(plane% 79228164875447930872087445504),(plane% 10058262819193723529682780160),(plane% 4294967296),(plane% 458217127294545023729664)]
theorem ready1760 : Ready board1760 :=
  NetStamp.Rows.certify (p := ⟨spec1760,pool1760,layout1760⟩) works1760 board1760 (by decide +kernel)

def board1761 : Board := [(plane% 636625074982366716561377525733626720),(plane% 17747108424446655679201479229450),(plane% 5316911983139668361560308037558730752),(plane% 1024)]
theorem ready1761 : Ready board1761 :=
  NetStamp.Rows.certify (p := ⟨spec1761,pool1761,layout1761⟩) works1761 board1761 (by decide +kernel)

def board1762 : Board := [(plane% 10384593717069655257060992658440192),(plane% 618970038089434211159113728),(plane% 36869201919517802948800970218199318528),(plane% 2305843009213693952),(plane% 36869201938048217911854596817674670338),(plane% 4)]
theorem ready1762 : Ready board1762 :=
  NetStamp.Rows.certify (p := ⟨spec1762,pool1762,layout1762⟩) works1762 board1762 (by decide +kernel)

def board1763 : Board := [(plane% 17281789362068234998087647036260220928),(plane% 2949955574832299052478117669763023584),(plane% 549755813888),(plane% 2951820764077049536796109370703288578),(plane% 819200)]
theorem ready1763 : Ready board1763 :=
  NetStamp.Rows.certify (p := ⟨spec1763,pool1763,layout1763⟩) works1763 board1763 (by decide +kernel)

def board1764 : Board := [(plane% 22423554500565875257974728152238887872),(plane% 2251799813685248),(plane% 140737488355328),(plane% 563122859409408),(plane% 2123786)]
theorem ready1764 : Ready board1764 :=
  NetStamp.Rows.certify (p := ⟨spec1764,pool1764,layout1764⟩) works1764 board1764 (by decide +kernel)

def board1765 : Board := [(plane% 10384593717069655257060992658440192),(plane% 633825300114114700748351602688),(plane% 19342813113834066795298816),(plane% 563672615223296),(plane% 626978720620026954816566427690834186)]
theorem ready1765 : Ready board1765 :=
  NetStamp.Rows.certify (p := ⟨spec1765,pool1765,layout1765⟩) works1765 board1765 (by decide +kernel)

def board1766 : Board := [(plane% 11956481111458451132248160713554436644),(plane% 35184372088832),(plane% 69206018),(plane% 4194304)]
theorem ready1766 : Ready board1766 :=
  NetStamp.Rows.certify (p := ⟨spec1766,pool1766,layout1766⟩) works1766 board1766 (by decide +kernel)

def board1767 : Board := [(plane% 5070602400912917605986812821504),(plane% 633980080397957236239875702784),(plane% 9474717932058323189760),(plane% 636667374000190074273260589571277378),(plane% 4)]
theorem ready1767 : Ready board1767 :=
  NetStamp.Rows.certify (p := ⟨spec1767,pool1767,layout1767⟩) works1767 board1767 (by decide +kernel)

def board1768 : Board := [(plane% 302231454903657293676544),(plane% 36893488147419103232),(plane% 8388616),(plane% 1259704976176772738248405596464390816),(plane% 605053205635266217793618)]
theorem ready1768 : Ready board1768 :=
  NetStamp.Rows.certify (p := ⟨spec1768,pool1768,layout1768⟩) works1768 board1768 (by decide +kernel)

def board1769 : Board := [(plane% 79228162514264337593543950336),(plane% 629321475796892291310829584),(plane% 159578208189131051061215232),(plane% 633784736532847731840789162438328320),(plane% 69888)]
theorem ready1769 : Ready board1769 :=
  NetStamp.Rows.certify (p := ⟨spec1769,pool1769,layout1769⟩) works1769 board1769 (by decide +kernel)

def board1770 : Board := [(plane% 22569538420623008987978431271612222050),(plane% 2596158332788331111873179229690120),(plane% 1024),(plane% 4)]
theorem ready1770 : Ready board1770 :=
  NetStamp.Rows.certify (p := ⟨spec1770,pool1770,layout1770⟩) works1770 board1770 (by decide +kernel)

def board1771 : Board := [(plane% 2361183241434824704002),(plane% 18014398509481984),(plane% 15258700143665461846835821424096870408),(plane% 4096),(plane% 544)]
theorem ready1771 : Ready board1771 :=
  NetStamp.Rows.certify (p := ⟨spec1771,pool1771,layout1771⟩) works1771 board1771 (by decide +kernel)

def board1772 : Board := [(plane% 42495826940399097368366903713254445930),(plane% 1180591620717411303424),(plane% 563087425929216),(plane% 13315401904797351638553888093634560)]
theorem ready1772 : Ready board1772 :=
  NetStamp.Rows.certify (p := ⟨spec1772,pool1772,layout1772⟩) works1772 board1772 (by decide +kernel)

def board1773 : Board := [(plane% 753905486876888146366859809706),(plane% 151115727451828646838272),(plane% 479615345916448342016),(plane% 274877906944),(plane% 68719476736)]
theorem ready1773 : Ready board1773 :=
  NetStamp.Rows.certify (p := ⟨spec1773,pool1773,layout1773⟩) works1773 board1773 (by decide +kernel)

def board1774 : Board := [(plane% 20532938021159418990286701215912890626),(plane% 42065717517973564459266599167197184),(plane% 81129638432316353143684219273280),(plane% 1237940076178868422318915584)]
theorem ready1774 : Ready board1774 :=
  NetStamp.Rows.certify (p := ⟨spec1774,pool1774,layout1774⟩) works1774 board1774 (by decide +kernel)

end Cube5.Network.F1.Batch70

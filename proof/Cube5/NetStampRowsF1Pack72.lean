import Cube5.NetStampRowsExpand
import Cube5.NetworkF1Pack72

noncomputable section
namespace Cube5.Network.F1.Batch72
open Cube5.NetStamp.Rows
set_option maxHeartbeats 80000000
set_option maxRecDepth 25000

def board1800 : Board := [(plane% 10384593717069655257060992658440192),(plane% 162259276829213363391578010288128),(plane% 170047723628210835906492483818881252),(plane% 2099202),(plane% 32768),(plane% 1024)]
theorem ready1800 : Ready board1800 :=
  NetStamp.Rows.certify (p := ⟨spec1800,pool1800,layout1800⟩) works1800 board1800 (by decide +kernel)

def board1801 : Board := [(plane% 18014398509481984),(plane% 469762048),(plane% 15258740698561605220598542905306443308),(plane% 2)]
theorem ready1801 : Ready board1801 :=
  NetStamp.Rows.certify (p := ⟨spec1801,pool1801,layout1801⟩) works1801 board1801 (by decide +kernel)

def board1802 : Board := [(plane% 5316911983139663491615228241121378304),(plane% 162259276829213363391578010288128),(plane% 31987646141630290853888),(plane% 563088499671040),(plane% 557056),(plane% 2099202),(plane% 4)]
theorem ready1802 : Ready board1802 :=
  NetStamp.Rows.certify (p := ⟨spec1802,pool1802,layout1802⟩) works1802 board1802 (by decide +kernel)

def board1803 : Board := [(plane% 633827717965825987600738943040),(plane% 1238885152454253169290545170),(plane% 4194304),(plane% 32),(plane% 4)]
theorem ready1803 : Ready board1803 :=
  NetStamp.Rows.certify (p := ⟨spec1803,pool1803,layout1803⟩) works1803 board1803 (by decide +kernel)

def board1804 : Board := [(plane% 27822152143350260112533370509153271808),(plane% 10776461509082579255025023483904),(plane% 18014398509481984),(plane% 2097154),(plane% 1048576),(plane% 4096)]
theorem ready1804 : Ready board1804 :=
  NetStamp.Rows.certify (p := ⟨spec1804,pool1804,layout1804⟩) works1804 board1804 (by decide +kernel)

def board1805 : Board := [(plane% 36893488147419103232),(plane% 33795175431021311033360),(plane% 637962921889025218813427736531278146),(plane% 4)]
theorem ready1805 : Ready board1805 :=
  NetStamp.Rows.certify (p := ⟨spec1805,pool1805,layout1805⟩) works1805 board1805 (by decide +kernel)

def board1806 : Board := [(plane% 36028797018963968),(plane% 590890285509519081472),(plane% 549755813888),(plane% 8388616),(plane% 21905508587532199946),(plane% 21905508587533245442)]
theorem ready1806 : Ready board1806 :=
  NetStamp.Rows.certify (p := ⟨spec1806,pool1806,layout1806⟩) works1806 board1806 (by decide +kernel)

def board1807 : Board := [(plane% 40846176814563605637452048273999167488),(plane% 1152921504606846976),(plane% 590295828500648034304),(plane% 310311387136)]
theorem ready1807 : Ready board1807 :=
  NetStamp.Rows.certify (p := ⟨spec1807,pool1807,layout1807⟩) works1807 board1807 (by decide +kernel)

def board1808 : Board := [(plane% 10384593717069655257060992658440192),(plane% 324518553658426726783156020576256),(plane% 158461160731807133703786725376),(plane% 2361183241434822606848),(plane% 293372383362584157474846579418475530),(plane% 524288),(plane% 36893488147419136000),(plane% 128)]
theorem ready1808 : Ready board1808 :=
  NetStamp.Rows.certify (p := ⟨spec1808,pool1808,layout1808⟩) works1808 board1808 (by decide +kernel)

def board1809 : Board := [(plane% 576460752303423488),(plane% 5912043516332411915380667540098515046),(plane% 604462909807315124224016),(plane% 557056),(plane% 1024),(plane% 512)]
theorem ready1809 : Ready board1809 :=
  NetStamp.Rows.certify (p := ⟨spec1809,pool1809,layout1809⟩) works1809 board1809 (by decide +kernel)

def board1810 : Board := [(plane% 10636667238056189296317824596791497698),(plane% 20769187434139310514121985316880384),(plane% 324518553658426726783156020576256),(plane% 914006506378959650897632016776986752),(plane% 8)]
theorem ready1810 : Ready board1810 :=
  NetStamp.Rows.certify (p := ⟨spec1810,pool1810,layout1810⟩) works1810 board1810 (by decide +kernel)

def board1811 : Board := [(plane% 1329227995784915872903807060280344576),(plane% 1298074214633706907132624082305024),(plane% 324518553658426726783156020576256),(plane% 310429483117918997767520256),(plane% 872305892040892319254595572141654016)]
theorem ready1811 : Ready board1811 :=
  NetStamp.Rows.certify (p := ⟨spec1811,pool1811,layout1811⟩) works1811 board1811 (by decide +kernel)

def board1812 : Board := [(plane% 288230376151711744),(plane% 140737488355328),(plane% 4398046511104),(plane% 22160723023871486630446793591274470666)]
theorem ready1812 : Ready board1812 :=
  NetStamp.Rows.certify (p := ⟨spec1812,pool1812,layout1812⟩) works1812 board1812 (by decide +kernel)

def board1813 : Board := [(plane% 162259276829213363391578010288128),(plane% 15576939148657955478678556655642902530),(plane% 343016121439633780871100215064526848),(plane% 1024),(plane% 8)]
theorem ready1813 : Ready board1813 :=
  NetStamp.Rows.certify (p := ⟨spec1813,pool1813,layout1813⟩) works1813 board1813 (by decide +kernel)

def board1814 : Board := [(plane% 10634158626037787235792733086865686528),(plane% 6189700344000855064758091776),(plane% 38685626227668133590597632),(plane% 2097154),(plane% 4096),(plane% 4835703278458516698825344)]
theorem ready1814 : Ready board1814 :=
  NetStamp.Rows.certify (p := ⟨spec1814,pool1814,layout1814⟩) works1814 board1814 (by decide +kernel)

def board1815 : Board := [(plane% 6647965395788908014857199492012179456),(plane% 10384593717069655257060992658440192),(plane% 459522084835728801959921528839966986),(plane% 4835703278458516698824704)]
theorem ready1815 : Ready board1815 :=
  NetStamp.Rows.certify (p := ⟨spec1815,pool1815,layout1815⟩) works1815 board1815 (by decide +kernel)

def board1816 : Board := [(plane% 151115727451828646838272),(plane% 34359738368),(plane% 9007199523176448),(plane% 5112425176840301873826855470437604322)]
theorem ready1816 : Ready board1816 :=
  NetStamp.Rows.certify (p := ⟨spec1816,pool1816,layout1816⟩) works1816 board1816 (by decide +kernel)

def board1817 : Board := [(plane% 1329227995784915872903807060280344576),(plane% 9444732965739290427392),(plane% 1125899906842624),(plane% 140737488355328),(plane% 274877906944),(plane% 576460770020163584)]
theorem ready1817 : Ready board1817 :=
  NetStamp.Rows.certify (p := ⟨spec1817,pool1817,layout1817⟩) works1817 board1817 (by decide +kernel)

def board1818 : Board := [(plane% 42343140980090576591227764401448428138),(plane% 36893488147419103232),(plane% 140737488355328),(plane% 4194304),(plane% 32768)]
theorem ready1818 : Ready board1818 :=
  NetStamp.Rows.certify (p := ⟨spec1818,pool1818,layout1818⟩) works1818 board1818 (by decide +kernel)

def board1819 : Board := [(plane% 20769187434139310514121985316880384),(plane% 10709112270728081983844148679016448),(plane% 1163074496311802311128034863223439360),(plane% 800),(plane% 5402828507906239689280013285940265170)]
theorem ready1819 : Ready board1819 :=
  NetStamp.Rows.certify (p := ⟨spec1819,pool1819,layout1819⟩) works1819 board1819 (by decide +kernel)

def board1820 : Board := [(plane% 1298074214633706907132624082305024),(plane% 13023437344835962404864),(plane% 1281123849568248166591359295725013622),(plane% 4194304)]
theorem ready1820 : Ready board1820 :=
  NetStamp.Rows.certify (p := ⟨spec1820,pool1820,layout1820⟩) works1820 board1820 (by decide +kernel)

def board1821 : Board := [(plane% 22461893957130072977200394641078222856),(plane% 9223372036854775808),(plane% 2744128889735658765167451822750697474),(plane% 4194304)]
theorem ready1821 : Ready board1821 :=
  NetStamp.Rows.certify (p := ⟨spec1821,pool1821,layout1821⟩) works1821 board1821 (by decide +kernel)

def board1822 : Board := [(plane% 351843720888320),(plane% 137438953472),(plane% 147722571377513857024),(plane% 1965893478213968061806639853001880442)]
theorem ready1822 : Ready board1822 :=
  NetStamp.Rows.certify (p := ⟨spec1822,pool1822,layout1822⟩) works1822 board1822 (by decide +kernel)

def board1823 : Board := [(plane% 2951821561465189265005316496349462528),(plane% 590295810358705651712),(plane% 529879195144520796937120603734016),(plane% 4)]
theorem ready1823 : Ready board1823 :=
  NetStamp.Rows.certify (p := ⟨spec1823,pool1823,layout1823⟩) works1823 board1823 (by decide +kernel)

def board1824 : Board := [(plane% 17290875881570670946437575404836356096),(plane% 3240075054759842553052140538570768992),(plane% 18446744073709551616),(plane% 9007199254741000),(plane% 8388608),(plane% 1024)]
theorem ready1824 : Ready board1824 :=
  NetStamp.Rows.certify (p := ⟨spec1824,pool1824,layout1824⟩) works1824 board1824 (by decide +kernel)

end Cube5.Network.F1.Batch72

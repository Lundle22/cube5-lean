import Cube5.NetStampRowsExpand
import Cube5.NetworkF1Pack36

noncomputable section
namespace Cube5.Network.F1.Batch36
open Cube5.NetStamp.Rows
set_option maxHeartbeats 80000000
set_option maxRecDepth 25000

def board900 : Board := [(plane% 884515923822221523514079710600495104),(plane% 28672),(plane% 19480338202589590558722),(plane% 237684492412877774534263964544),(plane% 8)]
theorem ready900 : Ready board900 :=
  NetStamp.Rows.certify (p := ⟨spec900,pool900,layout900⟩) works900 board900 (by decide +kernel)

def board901 : Board := [(plane% 576460752303423488),(plane% 1237940041591225036996380672),(plane% 14551754211705916641200228038983090184),(plane% 85916366311653711904028425558426338),(plane% 17408)]
theorem ready901 : Ready board901 :=
  NetStamp.Rows.certify (p := ⟨spec901,pool901,layout901⟩) works901 board901 (by decide +kernel)

def board902 : Board := [(plane% 10384593717069655257060992658440192),(plane% 1299341865233935136534120785510400),(plane% 584702522993158080955658820208820288),(plane% 12790222941732208640),(plane% 2535301200456458802993417523466),(plane% 4)]
theorem ready902 : Ready board902 :=
  NetStamp.Rows.certify (p := ⟨spec902,pool902,layout902⟩) works902 board902 (by decide +kernel)

def board903 : Board := [(plane% 20769187434139310514121985316880384),(plane% 876462152276959041943167303680),(plane% 625675575681873116351253099680995352),(plane% 626242215531682911772161436444527466)]
theorem ready903 : Ready board903 :=
  NetStamp.Rows.certify (p := ⟨spec903,pool903,layout903⟩) works903 board903 (by decide +kernel)

def board904 : Board := [(plane% 26172503135852565842959318214670024770),(plane% 43363832632985785184592986707591968),(plane% 40890706959538705352681619456),(plane% 2169856)]
theorem ready904 : Ready board904 :=
  NetStamp.Rows.certify (p := ⟨spec904,pool904,layout904⟩) works904 board904 (by decide +kernel)

def board905 : Board := [(plane% 3596639150003384631799630542504198144),(plane% 154742504910672534362390528),(plane% 18889465931478580854784),(plane% 1073741824),(plane% 1298074214633709212975908183275524),(plane% 40233693518616546798696235282)]
theorem ready905 : Ready board905 :=
  NetStamp.Rows.certify (p := ⟨spec905,pool905,layout905⟩) works905 board905 (by decide +kernel)

def board906 : Board := [(plane% 332310218828535602023122662199656450),(plane% 86932983738278261974248550399214130),(plane% 9739880870918643253248),(plane% 590025427255296),(plane% 8192)]
theorem ready906 : Ready board906 :=
  NetStamp.Rows.certify (p := ⟨spec906,pool906,layout906⟩) works906 board906 (by decide +kernel)

def board907 : Board := [(plane% 23573027778600176508878182022851170560),(plane% 946151590299546317147912331843600392),(plane% 2993440278644442294901594683357528064),(plane% 134217728),(plane% 2097762)]
theorem ready907 : Ready board907 :=
  NetStamp.Rows.certify (p := ⟨spec907,pool907,layout907⟩) works907 board907 (by decide +kernel)

def board908 : Board := [(plane% 34645935527560260118196069479913357320),(plane% 1869602134540912424855067704949243912),(plane% 5872976327987512049827674456068),(plane% 16384),(plane% 10384593719489880763920036319463490)]
theorem ready908 : Ready board908 :=
  NetStamp.Rows.certify (p := ⟨spec908,pool908,layout908⟩) works908 board908 (by decide +kernel)

def board909 : Board := [(plane% 9903520314283042199192993792),(plane% 38686239329707005300441088),(plane% 17408),(plane% 10384593717070276429550396616221952),(plane% 713073712135867505374408998938)]
theorem ready909 : Ready board909 :=
  NetStamp.Rows.certify (p := ⟨spec909,pool909,layout909⟩) works909 board909 (by decide +kernel)

def board910 : Board := [(plane% 16545822639628920706644339148880450378),(plane% 633980080397957236239875702784),(plane% 7186179585391259729345949902781284384),(plane% 7186184655993813602068688138569515040),(plane% 1024)]
theorem ready910 : Ready board910 :=
  NetStamp.Rows.certify (p := ⟨spec910,pool910,layout910⟩) works910 board910 (by decide +kernel)

def board911 : Board := [(plane% 459520807281532701584323664598007816),(plane% 2658456110412077878387361945699221504),(plane% 166153504424874788828449571807952896),(plane% 604462927821713096835072),(plane% 11632906),(plane% 512),(plane% 710660)]
theorem ready911 : Ready board911 :=
  NetStamp.Rows.certify (p := ⟨spec911,pool911,layout911⟩) works911 board911 (by decide +kernel)

def board912 : Board := [(plane% 22441431560948224065802253386088185856),(plane% 162893281692590622727715967468192),(plane% 85686842322427166394169653178241290),(plane% 2470154)]
theorem ready912 : Ready board912 :=
  NetStamp.Rows.certify (p := ⟨spec912,pool912,layout912⟩) works912 board912 (by decide +kernel)

def board913 : Board := [(plane% 550707986796290194636396041817919810),(plane% 1330566634818756883151787578865221632),(plane% 4835703278458516698824704),(plane% 28334198897217871282176),(plane% 954763121002545152),(plane% 1237940076179994322225959234)]
theorem ready913 : Ready board913 :=
  NetStamp.Rows.certify (p := ⟨spec913,pool913,layout913⟩) works913 board913 (by decide +kernel)

def board914 : Board := [(plane% 1267650600228229401496703205376),(plane% 11682668047760240847198292390453248),(plane% 3166601415133451224404255762878914),(plane% 584135931886368564670744563899203592)]
theorem ready914 : Ready board914 :=
  NetStamp.Rows.certify (p := ⟨spec914,pool914,layout914⟩) works914 board914 (by decide +kernel)

def board915 : Board := [(plane% 1298642133594657995161731286180601922),(plane% 21413924671880532759438534412559483618),(plane% 41538376106407554972939031341465600),(plane% 9444732965739290427392),(plane% 1257103757140271072666723623643914306),(plane% 8388608),(plane% 8)]
theorem ready915 : Ready board915 :=
  NetStamp.Rows.certify (p := ⟨spec915,pool915,layout915⟩) works915 board915 (by decide +kernel)

def board916 : Board := [(plane% 1330526069999549579810939684362649600),(plane% 14866531028759908276285109652493162),(plane% 581537258059440636739231755036164096),(plane% 581537258059421746714853922661367808)]
theorem ready916 : Ready board916 :=
  NetStamp.Rows.certify (p := ⟨spec916,pool916,layout916⟩) works916 board916 (by decide +kernel)

def board917 : Board := [(plane% 32299737293815285150136547428794368),(plane% 541337513638023480561977894917734432),(plane% 2097154),(plane% 643883562933308987227962736648),(plane% 584214526226002930091747922466048578)]
theorem ready917 : Ready board917 :=
  NetStamp.Rows.certify (p := ⟨spec917,pool917,layout917⟩) works917 board917 (by decide +kernel)

def board918 : Board := [(plane% 665344798485439217854847875746890336),(plane% 4325376),(plane% 10644208639224575681034826587190951946),(plane% 2964030774658447812414803683313729536)]
theorem ready918 : Ready board918 :=
  NetStamp.Rows.certify (p := ⟨spec918,pool918,layout918⟩) works918 board918 (by decide +kernel)

def board919 : Board := [(plane% 19245248306159350411064958011300413440),(plane% 19599665578316398592),(plane% 17747108790577004259438359478298),(plane% 38685626228407177236710400)]
theorem ready919 : Ready board919 :=
  NetStamp.Rows.certify (p := ⟨spec919,pool919,layout919⟩) works919 board919 (by decide +kernel)

def board920 : Board := [(plane% 77919049219149295255552),(plane% 5316912146547753547226282203888123904),(plane% 19342814014553992269398528),(plane% 15951077110838537201798840610940195078)]
theorem ready920 : Ready board920 :=
  NetStamp.Rows.certify (p := ⟨spec920,pool920,layout920⟩) works920 board920 (by decide +kernel)

def board921 : Board := [(plane% 294960745853262992753066925187694666),(plane% 643902905746422821294748991488),(plane% 10065923469541757681696),(plane% 1048576),(plane% 343218935312993566914607132321260416)]
theorem ready921 : Ready board921 :=
  NetStamp.Rows.certify (p := ⟨spec921,pool921,layout921⟩) works921 board921 (by decide +kernel)

def board922 : Board := [(plane% 634444912375599061157550227456),(plane% 302231454903657293676544),(plane% 19348329412013946237353984),(plane% 19342813708309217608204288),(plane% 595088433074758318339459594880391626)]
theorem ready922 : Ready board922 :=
  NetStamp.Rows.certify (p := ⟨spec922,pool922,layout922⟩) works922 board922 (by decide +kernel)

def board923 : Board := [(plane% 33241409006893624904579020655687630848),(plane% 20769187434139310514121985316880384),(plane% 1180591620717411303424),(plane% 5229213619562084405537044168704),(plane% 3574896387101231995234097988230552842),(plane% 162417892732450081197816159404704)]
theorem ready923 : Ready board923 :=
  NetStamp.Rows.certify (p := ⟨spec923,pool923,layout923⟩) works923 board923 (by decide +kernel)

def board924 : Board := [(plane% 5316912141595988520144044165697634304),(plane% 418547804603698787850639910799216970),(plane% 872305883434284344693682017742950664),(plane% 1134945796772)]
theorem ready924 : Ready board924 :=
  NetStamp.Rows.certify (p := ⟨spec924,pool924,layout924⟩) works924 board924 (by decide +kernel)

end Cube5.Network.F1.Batch36

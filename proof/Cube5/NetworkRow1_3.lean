import Cube5.NetworkF1Pack0
import Cube5.NetworkF1Pack13
import Cube5.NetworkF1Pack14
import Cube5.NetworkF1Pack15
import Cube5.NetworkF1Pack18
import Cube5.NetworkF1Pack2
import Cube5.NetworkF1Pack20
import Cube5.NetworkF1Pack26
import Cube5.NetworkF1Pack3
import Cube5.NetworkF1Pack33
import Cube5.NetworkF1Pack4
import Cube5.NetworkF1Pack5
import Cube5.NetworkF1Pack6
import Cube5.NetworkF1Pack7
import Cube5.NetworkF1Pack8
import Cube5.NetworkF1Pack9
import Cube5.NetworkFXPack0
import Cube5.NetworkFXPack1
import Cube5.NetworkFXPack2
import Cube5.NetworkFXPack3
import Cube5.NetworkFXPack4
import Cube5.NetworkFXPack5
import Cube5.NetworkFinish
import Cube5.NetworkPack0
import Cube5.NetworkPack1
import Cube5.NetworkPack2
import Cube5.NetworkPack3
import Cube5.NetworkPack5
import Cube5.QuadGroup0
import Cube5.QuadGroup2
import Cube5.QuadGroup7

noncomputable section
namespace Cube5.Network.Pairs.Row1_3
open QuadMask CenterTriangle.Sharp.Seat
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

def bags0 : List Bag := [(267390960,[5,9,25,30,35,105,107,109]),(4278255360,[11,36,37,43,49,56,81,106,111,116]),(1437226410,[12]),(4294901760,[15,18,19,57,65,67,69,72,117]),(4042322160,[28,103,108,113]),(1515870810,[53,61,63,64,73]),(16776960,[68,75,78,93,99,110,115,118,120,122])]
theorem q0 : Answered 1 3 (test ⟨FX.Batch3.spec94,FX.Batch3.pool94,FX.Batch3.layout94⟩ 1 3 bags0 4294967295) :=
  certify (p := ⟨FX.Batch3.spec94,FX.Batch3.pool94,FX.Batch3.layout94⟩) FX.Batch3.works94 _ _ _ _ (by decide +kernel)
def bags1 : List Bag := [(2576967270,[5,9]),(4294901760,[6,17,19,44,51,55,56,57,59,67,71,72,94,106,111,116,117,119]),(1717986918,[7,12,13,107]),(3435973836,[14,114]),(4278255360,[23,43,48,68,81,83,84,108,113,118,123]),(4042322160,[25,30,35]),(267390960,[37,45,47,49]),(16776960,[79,87,89])]
theorem q1 : Answered 1 3 (test ⟨Batch1.spec27,Batch1.pool27,Batch1.layout27⟩ 1 3 bags1 4294967295) :=
  certify (p := ⟨Batch1.spec27,Batch1.pool27,Batch1.layout27⟩) Batch1.works27 _ _ _ _ (by decide +kernel)
def bags2 : List Bag := [(18374966859414961920,[5,6,9,10,15,30,65,80,81,85,87,90,93,97,99,106]),(71777218556133120,[17,19]),(18446744069414584320,[18,21,23,43,96,111,116,117,118,121]),(14757395258967641292,[25,29,37,39,45,49]),(72056494543077120,[51,66,69,71]),(18446462603027742720,[52,57,67,105,107,108,110,115]),(17361641481138401520,[58])]
theorem q2 : Answered 1 3 (test ⟨F1.Batch0.spec19,F1.Batch0.pool19,F1.Batch0.layout19⟩ 1 3 bags2 18446744073709551615) :=
  certify (p := ⟨F1.Batch0.spec19,F1.Batch0.pool19,F1.Batch0.layout19⟩) F1.Batch0.works19 _ _ _ _ (by decide +kernel)
def bags3 : List Bag := [(2863311530,[4,8,9,15,16,19,34,39,44,59,60,64,69,94]),(3435973836,[10,13]),(1515870810,[11,21]),(4294901760,[28,32,53,100,101,103,107,108,109,111,113,116,117,118,119,120,122,124]),(1431677610,[47,52,67,72,76,78,97]),(4278255360,[71])]
theorem q3 : Answered 1 3 (test ⟨F1.Batch33.spec837,F1.Batch33.pool837,F1.Batch33.layout837⟩ 1 3 bags3 4294967295) :=
  certify (p := ⟨F1.Batch33.spec837,F1.Batch33.pool837,F1.Batch33.layout837⟩) F1.Batch33.works837 _ _ _ _ (by decide +kernel)
def bags4 : List Bag := [(12297829382473034410,[2]),(17361641481138401520,[4,20,70]),(281474976645120,[6,11,60,61,64,75,81,106,107,108]),(18374966859414961920,[7,8]),(18446744069414584320,[15,19,21,46,48,49,79,94,96,97,98,99,116,117,119,123]),(1085102596360827120,[25,26,27,29,34,37,43,44,54,59,69])]
theorem q4 : Answered 1 3 (test ⟨FX.Batch4.spec107,FX.Batch4.pool107,FX.Batch4.layout107⟩ 1 3 bags4 18446744073709551615) :=
  certify (p := ⟨FX.Batch4.spec107,FX.Batch4.pool107,FX.Batch4.layout107⟩) FX.Batch4.works107 _ _ _ _ (by decide +kernel)
def bags5 : List Bag := [(18374966859414961920,[6,15,18,19,25,37,44,49,56,84,93,106,108,109,111,113,114,116,117,119]),(1085350949055099120,[10,60,61,63,85]),(17298062221247451120,[14,30,35,36,38,86,110]),(14757395258967641292,[23]),(18446462603027742720,[52,58,67,72,73]),(18446744069414584320,[75,77,81,82,83,87,99])]
theorem q5 : Answered 1 3 (test ⟨F1.Batch4.spec117,F1.Batch4.pool117,F1.Batch4.layout117⟩ 1 3 bags5 18446744073709551615) :=
  certify (p := ⟨F1.Batch4.spec117,F1.Batch4.pool117,F1.Batch4.layout117⟩) F1.Batch4.works117 _ _ _ _ (by decide +kernel)
def bags6 : List Bag := [(859032780,[6,81,106,111,120,121]),(3435973836,[14,19,44,64,86,105,107,108,110,114,115,116,117,119,124]),(4042322160,[25,30,37,39,40,45,46,49,71,96]),(4294901760,[48,88,89,93,98,113,123]),(1010580540,[55,80])]
theorem q6 : Answered 1 3 (test ⟨F1.Batch13.spec325,F1.Batch13.pool325,F1.Batch13.layout325⟩ 1 3 bags6 4294967295) :=
  certify (p := ⟨F1.Batch13.spec325,F1.Batch13.pool325,F1.Batch13.layout325⟩) F1.Batch13.works325 _ _ _ _ (by decide +kernel)
def bags7 : List Bag := [(4278255360,[6,68,81,86,87,89,94,106,111,116,117,118]),(252702960,[7,8,12,15,16,19,40,115]),(1515870810,[25,30,35,37,49]),(1717986918,[26,29,76,101]),(2863311530,[27,52,67,72,102]),(4042322160,[32]),(16776960,[77]),(2526451350,[80,85,90]),(4294901760,[82,107])]
theorem q7 : Answered 1 3 (test ⟨FX.Batch2.spec69,FX.Batch2.pool69,FX.Batch2.layout69⟩ 1 3 bags7 4294967295) :=
  certify (p := ⟨FX.Batch2.spec69,FX.Batch2.pool69,FX.Batch2.layout69⟩) FX.Batch2.works69 _ _ _ _ (by decide +kernel)
def bags8 : List Bag := [(2863311530,[4,11,12,14,20,54,79]),(4278255360,[5,6,8,9,75,81,83,106,107,108,109,114,119]),(4042322160,[21,95,96]),(4294901760,[25,29,30,37,40,49,90,100,101,102,105,111,115,116,117,120]),(252702960,[45,70])]
theorem q8 : Answered 1 3 (test ⟨FX.Batch2.spec51,FX.Batch2.pool51,FX.Batch2.layout51⟩ 1 3 bags8 4294967295) :=
  certify (p := ⟨FX.Batch2.spec51,FX.Batch2.pool51,FX.Batch2.layout51⟩) FX.Batch2.works51 _ _ _ _ (by decide +kernel)
def bags9 : List Bag := [(43690,[2,12,17,22,32,42,47,92,97,122]),(61680,[5,57,67,72,83,87,88,89,93]),(52428,[6,7,9,16,21,81,106]),(26214,[8,15,19,20,70]),(4080,[18,115,118]),(15420,[75,99,117]),(13260,[107,109,111,116])]
theorem q9 : Answered 1 3 (test ⟨F1.Batch9.spec242,F1.Batch9.pool242,F1.Batch9.layout242⟩ 1 3 bags9 65535) :=
  certify (p := ⟨F1.Batch9.spec242,F1.Batch9.pool242,F1.Batch9.layout242⟩) F1.Batch9.works242 _ _ _ _ (by decide +kernel)
def bags10 : List Bag := [(6149008514797120170,[2,4,7,12,54]),(1148435428713435120,[15,17]),(17361641481138401520,[19,34,44]),(18446462603027742720,[20,45,46,48,65,95,100,102,110,115]),(14757395258967641292,[27,52,67,72,77]),(281474976645120,[60,61,63,111,116,117,120,121,123]),(18446744069414584320,[75,87,93,113,118])]
theorem q10 : Answered 1 3 (test ⟨F1.Batch20.spec509,F1.Batch20.pool509,F1.Batch20.layout509⟩ 1 3 bags10 18446744073709551615) :=
  certify (p := ⟨F1.Batch20.spec509,F1.Batch20.pool509,F1.Batch20.layout509⟩) F1.Batch20.works509 _ _ _ _ (by decide +kernel)
def bags11 : List Bag := [(4278255360,[5,6,9,61,81,106,107,109,111,114,116,117,119,124]),(4042322160,[12,22,50,55,57,58,65,67,69,72]),(267390960,[15,19]),(3435973836,[25,26,27,35,36,37,49]),(4294901760,[43,75,78,79,93,99,118]),(1431677610,[100,101,103,108,113])]
theorem q11 : Answered 1 3 (test ⟨FX.Batch3.spec96,FX.Batch3.pool96,FX.Batch3.layout96⟩ 1 3 bags11 4294967295) :=
  certify (p := ⟨FX.Batch3.spec96,FX.Batch3.pool96,FX.Batch3.layout96⟩) FX.Batch3.works96 _ _ _ _ (by decide +kernel)
def bags12 : List Bag := [(18446744069414584320,[56,108,111]),(18374966859414961920,[8,12,15,16,69,94]),(7378697629483820646,[25,34,37,44,49]),(12297829382473034410,[30,35]),(14757395258967641292,[38]),(72056494543077120,[42,81,82,84,89,102]),(18446462603027742720,[46,75,83,87,93,96,98,99,121]),(11067990150089369190,[47,48]),(17361641481138401520,[52,67,72,117])]
theorem q12 : Answered 1 3 (test ⟨FX.Batch4.spec102,FX.Batch4.pool102,FX.Batch4.layout102⟩ 1 3 bags12 18446744073709551615) :=
  certify (p := ⟨FX.Batch4.spec102,FX.Batch4.pool102,FX.Batch4.layout102⟩) FX.Batch4.works102 _ _ _ _ (by decide +kernel)
def bags13 : List Bag := [(2863311530,[4,8,12,29,34,44,61,63,64,79]),(1431677610,[9,59,84,99]),(4042322160,[14]),(16776960,[15,16]),(4278255360,[18,43,68]),(4294901760,[19,40,75,90,94,106,107,109,113,115,118,119,124]),(1717986918,[51,71]),(2576967270,[55,57,72,87,93,97,117])]
theorem q13 : Answered 1 3 (test ⟨Batch0.spec3,Batch0.pool3,Batch0.layout3⟩ 1 3 bags13 4294967295) :=
  certify (p := ⟨Batch0.spec3,Batch0.pool3,Batch0.layout3⟩) Batch0.works3 _ _ _ _ (by decide +kernel)
def bags14 : List Bag := [(4042322160,[2,22,52,67,72,97]),(859032780,[9,48,98,109,114,117,118,119,123]),(4278255360,[15,17,19,32,42,92,122]),(252702960,[54,69,74]),(4294901760,[60,61,63,65,80,90,105,107,108])]
theorem q14 : Answered 1 3 (test ⟨FX.Batch2.spec71,FX.Batch2.pool71,FX.Batch2.layout71⟩ 1 3 bags14 4294967295) :=
  certify (p := ⟨FX.Batch2.spec71,FX.Batch2.pool71,FX.Batch2.layout71⟩) FX.Batch2.works71 _ _ _ _ (by decide +kernel)
def bags15 : List Bag := [(4042322160,[6,32,35,40,75,80,84,87,90,99,105,107,109,115]),(1515870810,[17]),(4278255360,[26,28,76,101,116]),(4294901760,[44,114,118,119,124]),(267390960,[51,52,53,67,72,77,78,103]),(4027518960,[108,113])]
theorem q15 : Answered 1 3 (test ⟨FX.Batch2.spec50,FX.Batch2.pool50,FX.Batch2.layout50⟩ 1 3 bags15 4294967295) :=
  certify (p := ⟨FX.Batch2.spec50,FX.Batch2.pool50,FX.Batch2.layout50⟩) FX.Batch2.works50 _ _ _ _ (by decide +kernel)
def bags16 : List Bag := [(2863311530,[5,9,55,75,81,87,96,97,99,105,107]),(3435973836,[10,11,13,18,23,43,61]),(4042322160,[21,71,120,121,123]),(4294901760,[22,27,47,57,67,72]),(4278255360,[60,63,64]),(1010580540,[73])]
theorem q16 : Answered 1 3 (test ⟨Batch0.spec0,Batch0.pool0,Batch0.layout0⟩ 1 3 bags16 4294967295) :=
  certify (p := ⟨Batch0.spec0,Batch0.pool0,Batch0.layout0⟩) Batch0.works0 _ _ _ _ (by decide +kernel)
def bags17 : List Bag := [(115341536360906404779899502576747487978354537254490211650198994186870666100480,[4,29,79]),(92633671389852956338856788006950326282615987732512451231566067206330503711948,[14]),(108980789870415242751596221184647442685430573802955824978313020242741769072880,[19]),(1766820105243087041267848467410591423984541569332480386830530571262689280,[20,46,48,98]),(115792089237316195423570985008687907852929702298719625575994209400481361428480,[23,101,102,103,113]),(115790322417210952336529717160220497262186272106556906860092653394915770695680,[50,54,58,65,66,68,73,74,118]),(115792089237316195417293883273301227089774477609353836086800156426807153786880,[84])]
theorem q17 : Answered 1 3 (test ⟨FX.Batch3.spec95,FX.Batch3.pool95,FX.Batch3.layout95⟩ 1 3 bags17 115792089237316195423570985008687907853269984665640564039457584007913129639935) :=
  certify (p := ⟨FX.Batch3.spec95,FX.Batch3.pool95,FX.Batch3.layout95⟩) FX.Batch3.works95 _ _ _ _ (by decide +kernel)
def bags18 : List Bag := [(15420,[56,71]),(21930,[7,8,9,12,13,16]),(65280,[25,37,40,49,90,100,103,105,107,113,115,118]),(43690,[38,39,64,114]),(52428,[50,51,53]),(61680,[60,61,63]),(4080,[88,89])]
theorem q18 : Answered 1 3 (test ⟨FX.Batch0.spec24,FX.Batch0.pool24,FX.Batch0.layout24⟩ 1 3 bags18 65535) :=
  certify (p := ⟨FX.Batch0.spec24,FX.Batch0.pool24,FX.Batch0.layout24⟩) FX.Batch0.works24 _ _ _ _ (by decide +kernel)
def bags19 : List Bag := [(3435973836,[2]),(4042322160,[4,29,52,54,57,67,76]),(1515870810,[12,20,26,28,101,118,121]),(267390960,[39,61,63,64]),(4294901760,[45,70,85,95,98,120,122,123]),(16776960,[78,86,88])]
theorem q19 : Answered 1 3 (test ⟨F1.Batch3.spec77,F1.Batch3.pool77,F1.Batch3.layout77⟩ 1 3 bags19 4294967295) :=
  certify (p := ⟨F1.Batch3.spec77,F1.Batch3.pool77,F1.Batch3.layout77⟩) F1.Batch3.works77 _ _ _ _ (by decide +kernel)
def bags20 : List Bag := [(17361641481138401520,[10,36,38,39,61,89,110,114,120,122]),(3689348817318890700,[18,43,93]),(18446744069414584320,[54,60,63,64,83]),(281474976645120,[59,79,82,84,99]),(18446462603027742720,[69,75,76,78,87]),(18374966859414961920,[70])]
theorem q20 : Answered 1 3 (test ⟨FX.Batch3.spec90,FX.Batch3.pool90,FX.Batch3.layout90⟩ 1 3 bags20 18446744073709551615) :=
  certify (p := ⟨FX.Batch3.spec90,FX.Batch3.pool90,FX.Batch3.layout90⟩) FX.Batch3.works90 _ _ _ _ (by decide +kernel)
def bags21 : List Bag := [(4042322160,[4,12,13,29,34,79,84,99]),(4278255360,[6,56,106,115]),(3435973836,[10]),(1010580540,[11,21,96,121]),(859032780,[15,19,35,40,90]),(4294901760,[46,48,85,95,98,123]),(3284352060,[94,119])]
theorem q21 : Answered 1 3 (test ⟨FX.Batch4.spec123,FX.Batch4.pool123,FX.Batch4.layout123⟩ 1 3 bags21 4294967295) :=
  certify (p := ⟨FX.Batch4.spec123,FX.Batch4.pool123,FX.Batch4.layout123⟩) FX.Batch4.works123 _ _ _ _ (by decide +kernel)
def bags22 : List Bag := [(340277174703306882242637262502835978240,[5,25,27,30,32,37,47,48,49,80]),(5192296857325901809197342131159040,[90,95,96,115]),(320265757102059730318470218759311257840,[50]),(338958311018522360492699998064329424640,[59,73,74]),(5192217631581239183526061278167040,[60,61,63,111]),(340282366841710300967557013907638845440,[85]),(340282366920938463444927863358058659840,[100,105,120]),(79228162514264337589248983040,[101,106])]
theorem q22 : Answered 1 3 (test ⟨FX.Batch2.spec55,FX.Batch2.pool55,FX.Batch2.layout55⟩ 1 3 bags22 340282366920938463463374607431768211455) :=
  certify (p := ⟨FX.Batch2.spec55,FX.Batch2.pool55,FX.Batch2.layout55⟩) FX.Batch2.works55 _ _ _ _ (by decide +kernel)
def bags23 : List Bag := [(4294901760,[7,27,32,35,45,57,72,75,77,99,102,105]),(4027518960,[11]),(3435973836,[14,59,60,64,69]),(16776960,[23,43,93,120,123]),(4042322160,[51,54,66,71]),(4278255360,[100,101,103])]
theorem q23 : Answered 1 3 (test ⟨FX.Batch3.spec88,FX.Batch3.pool88,FX.Batch3.layout88⟩ 1 3 bags23 4294967295) :=
  certify (p := ⟨FX.Batch3.spec88,FX.Batch3.pool88,FX.Batch3.layout88⟩) FX.Batch3.works88 _ _ _ _ (by decide +kernel)
def bags24 : List Bag := [(16776960,[6,21,82,87,96,97,99,106,111,121]),(3435973836,[10,11,13,85]),(4042322160,[14,36,60,61,63,86]),(4278255360,[55,56,58,68,74]),(4294901760,[75,81,93,116,118])]
theorem q24 : Answered 1 3 (test ⟨FX.Batch4.spec116,FX.Batch4.pool116,FX.Batch4.layout116⟩ 1 3 bags24 4294967295) :=
  certify (p := ⟨FX.Batch4.spec116,FX.Batch4.pool116,FX.Batch4.layout116⟩) FX.Batch4.works116 _ _ _ _ (by decide +kernel)
def bags25 : List Bag := [(12297829382473034410,[2]),(281474976645120,[5,8,9,57,72,79,83,97,109,122,124]),(17361641481138401520,[38,85,86,87,110]),(18374966859414961920,[46,47,48,96]),(14757395258967641292,[70]),(18446462603027742720,[118,121]),(18446744069414584320,[103,113,123])]
theorem q25 : Answered 1 3 (test ⟨FX.Batch0.spec10,FX.Batch0.pool10,FX.Batch0.layout10⟩ 1 3 bags25 18446744073709551615) :=
  certify (p := ⟨FX.Batch0.spec10,FX.Batch0.pool10,FX.Batch0.layout10⟩) FX.Batch0.works10 _ _ _ _ (by decide +kernel)
def bags26 : List Bag := [(4042322160,[9,44,69,84,94]),(4294901760,[13,51,60,61,63,76,100,101,102,103,113]),(3435973836,[14,29,39]),(1431677610,[22,77,82]),(2863311530,[27,32,42,122])]
theorem q26 : Answered 1 3 (test ⟨FX.Batch2.spec56,FX.Batch2.pool56,FX.Batch2.layout56⟩ 1 3 bags26 4294967295) :=
  certify (p := ⟨FX.Batch2.spec56,FX.Batch2.pool56,FX.Batch2.layout56⟩) FX.Batch2.works56 _ _ _ _ (by decide +kernel)
def bags27 : List Bag := [(61680,[12,16,20,34,40,45,48,65,66,69,75,80,85,90,94,95]),(43690,[13,86,88,89,123]),(38550,[15,17]),(52428,[23,73,98])]
theorem q27 : Answered 1 3 (test ⟨FX.Batch1.spec45,FX.Batch1.pool45,FX.Batch1.layout45⟩ 1 3 bags27 65535) :=
  certify (p := ⟨FX.Batch1.spec45,FX.Batch1.pool45,FX.Batch1.layout45⟩) FX.Batch1.works45 _ _ _ _ (by decide +kernel)
def bags28 : List Bag := [(272225893536750770770699685945414569164,[12]),(340282366841710300967557013907638845440,[18,34,44,94]),(320265757102059730318470218759311257840,[20]),(226413559313153607979257138616992421290,[26,76]),(340277174703306882242637262502835978240,[27,52,67,72,74,100,101,102]),(338958311018522360492699998064329424640,[28]),(113868807607784855478016405599735666090,[50,51,53,55,65])]
theorem q28 : Answered 1 3 (test ⟨FX.Batch4.spec110,FX.Batch4.pool110,FX.Batch4.layout110⟩ 1 3 bags28 340282366920938463463374607431768211455) :=
  certify (p := ⟨FX.Batch4.spec110,FX.Batch4.pool110,FX.Batch4.layout110⟩) FX.Batch4.works110 _ _ _ _ (by decide +kernel)
def bags29 : List Bag := [(340277174703306882242637262502835978240,[60,64,66]),(320265757102059730318470218759311257840,[23,48,92,97,98]),(20016609818878733161180927561024205040,[25,35,36,37,45,49,88,114]),(340282366920938463444927863358058659840,[46,72,113,119,120,123,124]),(338958311018522360492699998064329424640,[51]),(340282366841710300967557013907638845440,[75,79])]
theorem q29 : Answered 1 3 (test ⟨FX.Batch3.spec86,FX.Batch3.pool86,FX.Batch3.layout86⟩ 1 3 bags29 340282366920938463463374607431768211455) :=
  certify (p := ⟨FX.Batch3.spec86,FX.Batch3.pool86,FX.Batch3.layout86⟩) FX.Batch3.works86 _ _ _ _ (by decide +kernel)
def bags30 : List Bag := [(1324055902416102988977799012559159040,[2,77,78]),(80066439275514932579617554689827814460,[10,60]),(340282366920938463444927863358058659840,[23,43,83,87,101]),(80767410047382281220841095343535604540,[36,86,110]),(272225893536750770770699685945414569164,[50]),(338958311018522360492699998064329424640,[54,59,64,82,84,102]),(320265757102059730318470218759311257840,[55]),(259514956873556182252223436018002215740,[63]),(340277174703306882242637262502835978240,[89])]
theorem q30 : Answered 1 3 (test ⟨FX.Batch0.spec14,FX.Batch0.pool14,FX.Batch0.layout14⟩ 1 3 bags30 340282366920938463463374607431768211455) :=
  certify (p := ⟨FX.Batch0.spec14,FX.Batch0.pool14,FX.Batch0.layout14⟩) FX.Batch0.works14 _ _ _ _ (by decide +kernel)
def bags31 : List Bag := [(115341536360906404779899502576747487978354537254490211650198994186870666100480,[14]),(115792089237316195417293883273301227089774477609353836086800156426807153786880,[17,39,42,43,44,92]),(115792089237316195423570985008687907852929702298719625575994209400481361428480,[18,23,121,122,123]),(40867796201405716031848582944242791007036465176108434366867382591028163402330,[21]),(115790322417210952336529717160220497262186272106556906860092653394915770695680,[52]),(38597952019140479503537417619051772814784565741574740406274171540303496194730,[53,58,68]),(6811299366900952677513383002322830547394270029996557842901117513206045143280,[99]),(115792089210356248762697446947946071893095522863849111501270640965525260206080,[85]),(6811299366900952671974763824040465168139660009967920058318129595258214871280,[101])]
theorem q31 : Answered 1 3 (test ⟨F1.Batch18.spec455,F1.Batch18.pool455,F1.Batch18.layout455⟩ 1 3 bags31 115792089237316195423570985008687907853269984665640564039457584007913129639935) :=
  certify (p := ⟨F1.Batch18.spec455,F1.Batch18.pool455,F1.Batch18.layout455⟩) F1.Batch18.works455 _ _ _ _ (by decide +kernel)
def bags32 : List Bag := [(14757395258967641292,[5,7,8,9,52,57,67,109]),(18374966859414961920,[6,36,83,84,99,107,121]),(17361641481138401520,[13]),(72056494543077120,[38]),(18446462603027742720,[26,27,29,39]),(18446744069414584320,[47,72,97]),(14068334001739580220,[122,123])]
theorem q32 : Answered 1 3 (test ⟨FX.Batch0.spec9,FX.Batch0.pool9,FX.Batch0.layout9⟩ 1 3 bags32 18446744073709551615) :=
  certify (p := ⟨FX.Batch0.spec9,FX.Batch0.pool9,FX.Batch0.layout9⟩) FX.Batch0.works9 _ _ _ _ (by decide +kernel)
def bags33 : List Bag := [(2779077210,[8,12,16]),(4042322160,[32,55,59,61,64,74,85,89,109]),(3435973836,[53,58,65,66,69]),(4278255360,[71]),(4294901760,[75,76,78])]
theorem q33 : Answered 1 3 (test ⟨FX.Batch4.spec115,FX.Batch4.pool115,FX.Batch4.layout115⟩ 1 3 bags33 4294967295) :=
  certify (p := ⟨FX.Batch4.spec115,FX.Batch4.pool115,FX.Batch4.layout115⟩) FX.Batch4.works115 _ _ _ _ (by decide +kernel)
def bags34 : List Bag := [(18446744069414584320,[17,30,67,70,85,95,105,120]),(18374966859414961920,[7,12,22,52,57]),(14757395258967641292,[35,36,38,45]),(72056494543077120,[51,54]),(18446462603027742720,[53,103]),(281474976645120,[109])]
theorem q34 : Answered 1 3 (test ⟨FX.Batch3.spec82,FX.Batch3.pool82,FX.Batch3.layout82⟩ 1 3 bags34 18446744073709551615) :=
  certify (p := ⟨FX.Batch3.spec82,FX.Batch3.pool82,FX.Batch3.layout82⟩) FX.Batch3.works82 _ _ _ _ (by decide +kernel)
def bags35 : List Bag := [(3435973836,[2,7,9,17,56,109]),(1010580540,[5,8,20,30,40,65,80,90]),(4042322160,[13,18,23,35]),(4294901760,[69,122,124]),(3275539260,[64])]
theorem q35 : Answered 1 3 (test ⟨F1.Batch7.spec182,F1.Batch7.pool182,F1.Batch7.layout182⟩ 1 3 bags35 4294967295) :=
  certify (p := ⟨F1.Batch7.spec182,F1.Batch7.pool182,F1.Batch7.layout182⟩) F1.Batch7.works182 _ _ _ _ (by decide +kernel)
def bags36 : List Bag := [(2863311530,[4,26,28,29,76,77,80,84,86,89]),(1717986918,[30,40]),(2526451350,[11,21,36,39,61]),(3435973836,[12,75]),(4294901760,[92])]
theorem q36 : Answered 1 3 (test ⟨FX.Batch1.spec42,FX.Batch1.pool42,FX.Batch1.layout42⟩ 1 3 bags36 4294967295) :=
  certify (p := ⟨FX.Batch1.spec42,FX.Batch1.pool42,FX.Batch1.layout42⟩) FX.Batch1.works42 _ _ _ _ (by decide +kernel)
def bags37 : List Bag := [(18446462603027742720,[18,65,66,68]),(18374966859414961920,[54,70,74]),(14757395258967641292,[29]),(17361641481138401520,[27,47,77]),(4340410370284600380,[43]),(72056494543077120,[53,58,73])]
theorem q37 : Answered 1 3 (test ⟨F1.Batch0.spec2,F1.Batch0.pool2,F1.Batch0.layout2⟩ 1 3 bags37 18446744073709551615) :=
  certify (p := ⟨F1.Batch0.spec2,F1.Batch0.pool2,F1.Batch0.layout2⟩) F1.Batch0.works2 _ _ _ _ (by decide +kernel)
def bags38 : List Bag := [(61680,[22,42,82]),(65280,[25,28,37,43,53,78,86,88,93]),(49980,[34,46,48,98]),(15420,[121])]
theorem q38 : Answered 1 3 (test ⟨FX.Batch1.spec34,FX.Batch1.pool34,FX.Batch1.layout34⟩ 1 3 bags38 65535) :=
  certify (p := ⟨FX.Batch1.spec34,FX.Batch1.pool34,FX.Batch1.layout34⟩) FX.Batch1.works34 _ _ _ _ (by decide +kernel)
def bags39 : List Bag := [(11067990150089369190,[11,64]),(7378697629483820646,[21,121]),(18446462603027742720,[32,47,82,86,89]),(14757395258967641292,[40,45,115]),(17361641481138401520,[50]),(18374966859414961920,[74]),(14757226373981654220,[100,110])]
theorem q39 : Answered 1 3 (test ⟨FX.Batch3.spec81,FX.Batch3.pool81,FX.Batch3.layout81⟩ 1 3 bags39 18446744073709551615) :=
  certify (p := ⟨FX.Batch3.spec81,FX.Batch3.pool81,FX.Batch3.layout81⟩) FX.Batch3.works81 _ _ _ _ (by decide +kernel)
def bags40 : List Bag := [(2863311530,[5,7,8,16,17,52]),(3435973836,[36,82,89,94]),(4278255360,[34,55,58,59,64,124]),(4042322160,[53]),(267390960,[73])]
theorem q40 : Answered 1 3 (test ⟨FX.Batch2.spec52,FX.Batch2.pool52,FX.Batch2.layout52⟩ 1 3 bags40 4294967295) :=
  certify (p := ⟨FX.Batch2.spec52,FX.Batch2.pool52,FX.Batch2.layout52⟩) FX.Batch2.works52 _ _ _ _ (by decide +kernel)
def bags41 : List Bag := [(26214,[2,7,8,16,59]),(27030,[6]),(43690,[14]),(61680,[11,71]),(4080,[21,36,39]),(65280,[35,45,46,90,95,121]),(13260,[68])]
theorem q41 : Answered 1 3 (test ⟨Batch3.spec70,Batch3.pool70,Batch3.layout70⟩ 1 3 bags41 65535) :=
  certify (p := ⟨Batch3.spec70,Batch3.pool70,Batch3.layout70⟩) Batch3.works70 _ _ _ _ (by decide +kernel)
def bags42 : List Bag := [(18446744069414584320,[79,84,124]),(3732415143318664140,[17,77,92,102,119]),(12297829382473034410,[20,105,120]),(18374966859414961920,[22,57,71,73]),(14757395258967641292,[42])]
theorem q42 : Answered 1 3 (test ⟨FX.Batch0.spec19,FX.Batch0.pool19,FX.Batch0.layout19⟩ 1 3 bags42 18446744073709551615) :=
  certify (p := ⟨FX.Batch0.spec19,FX.Batch0.pool19,FX.Batch0.layout19⟩) FX.Batch0.works19 _ _ _ _ (by decide +kernel)
def bags43 : List Bag := [(267390960,[18,44,56,114,124]),(2863311530,[13]),(4042322160,[34,95,105,120]),(4278255360,[32,39,92,122]),(1437226410,[94])]
theorem q43 : Answered 1 3 (test ⟨FX.Batch2.spec60,FX.Batch2.pool60,FX.Batch2.layout60⟩ 1 3 bags43 4294967295) :=
  certify (p := ⟨FX.Batch2.spec60,FX.Batch2.pool60,FX.Batch2.layout60⟩) FX.Batch2.works60 _ _ _ _ (by decide +kernel)
def bags44 : List Bag := [(226854911280625642308916404954512140970,[30,35,38,39,46,96]),(80066439275514932579617554689827814460,[53,68,73,78,93]),(320265757102059730318470218759311257840,[77,102]),(338958311018522360492699998064329424640,[88]),(340277174703306882242637262502835978240,[97]),(340282366841710300967557013907638845440,[100,101])]
theorem q44 : Answered 1 3 (test ⟨FX.Batch1.spec48,FX.Batch1.pool48,FX.Batch1.layout48⟩ 1 3 bags44 340282366920938463463374607431768211455) :=
  certify (p := ⟨FX.Batch1.spec48,FX.Batch1.pool48,FX.Batch1.layout48⟩) FX.Batch1.works48 _ _ _ _ (by decide +kernel)
def bags45 : List Bag := [(18446744069414584320,[38,100,110]),(3689348817318890700,[40,65]),(1148435428713435120,[50]),(17361641481138401520,[51]),(18374966859414961920,[53,54,66,70]),(18446462603027742720,[71,90,95])]
theorem q45 : Answered 1 3 (test ⟨FX.Batch2.spec54,FX.Batch2.pool54,FX.Batch2.layout54⟩ 1 3 bags45 18446744073709551615) :=
  certify (p := ⟨FX.Batch2.spec54,FX.Batch2.pool54,FX.Batch2.layout54⟩) FX.Batch2.works54 _ _ _ _ (by decide +kernel)
def bags46 : List Bag := [(16776960,[16,23,48,65,121,123]),(2779077210,[26,101,105,107,110,115]),(4294901760,[57,76]),(2863311530,[56]),(4042322160,[82])]
theorem q46 : Answered 1 3 (test ⟨F1.Batch15.spec379,F1.Batch15.pool379,F1.Batch15.layout379⟩ 1 3 bags46 4294967295) :=
  certify (p := ⟨F1.Batch15.spec379,F1.Batch15.pool379,F1.Batch15.layout379⟩) F1.Batch15.works379 _ _ _ _ (by decide +kernel)
def bags47 : List Bag := [(6148914692668172970,[5]),(18446744069414584320,[83,88]),(18374966859414961920,[57,66,69]),(14757395258967641292,[43]),(17361641481138401520,[50,53,65]),(281474976645120,[87]),(18446462603027742720,[77,78,89,95])]
theorem q47 : Answered 1 3 (test ⟨FX.Batch3.spec83,FX.Batch3.pool83,FX.Batch3.layout83⟩ 1 3 bags47 18446744073709551615) :=
  certify (p := ⟨FX.Batch3.spec83,FX.Batch3.pool83,FX.Batch3.layout83⟩) FX.Batch3.works83 _ _ _ _ (by decide +kernel)
def bags48 : List Bag := [(12297829382473034410,[2,47,92]),(72056494543077120,[13,88]),(17361641481138401520,[9]),(7378697629483820646,[16,20]),(18446744069414584320,[51,76,100,102]),(18446462603027742720,[78,83]),(18374966859414961920,[82])]
theorem q48 : Answered 1 3 (test ⟨FX.Batch0.spec2,FX.Batch0.pool2,FX.Batch0.layout2⟩ 1 3 bags48 18446744073709551615) :=
  certify (p := ⟨FX.Batch0.spec2,FX.Batch0.pool2,FX.Batch0.layout2⟩) FX.Batch0.works2 _ _ _ _ (by decide +kernel)
def bags49 : List Bag := [(4278255360,[45,47,50,52,55,56,105]),(4042322160,[22,97,122]),(2863311530,[17]),(2857719210,[53,103]),(4294901760,[86])]
theorem q49 : Answered 1 3 (test ⟨FX.Batch2.spec63,FX.Batch2.pool63,FX.Batch2.layout63⟩ 1 3 bags49 4294967295) :=
  certify (p := ⟨FX.Batch2.spec63,FX.Batch2.pool63,FX.Batch2.layout63⟩) FX.Batch2.works63 _ _ _ _ (by decide +kernel)
def bags50 : List Bag := [(18446462603027742720,[4,26,28,34,44,94]),(12297829382473034410,[10,13,14]),(17361641481138401520,[23,73]),(18374966859414961920,[66])]
theorem q50 : Answered 1 3 (test ⟨FX.Batch0.spec20,FX.Batch0.pool20,FX.Batch0.layout20⟩ 1 3 bags50 18446744073709551615) :=
  certify (p := ⟨FX.Batch0.spec20,FX.Batch0.pool20,FX.Batch0.layout20⟩) FX.Batch0.works20 _ _ _ _ (by decide +kernel)
def bags51 : List Bag := [(320265757102059730318470218759311257840,[5,40,45,98]),(340282366841710300967557013907638845440,[22,42,82,83,92]),(272225893536750770770699685945414569164,[29]),(338958311018522360492699998064329424640,[59]),(340277174703306882242637262502835978240,[70]),(340282366920938463444927863358058659840,[88])]
theorem q51 : Answered 1 3 (test ⟨FX.Batch1.spec47,FX.Batch1.pool47,FX.Batch1.layout47⟩ 1 3 bags51 340282366920938463463374607431768211455) :=
  certify (p := ⟨FX.Batch1.spec47,FX.Batch1.pool47,FX.Batch1.layout47⟩) FX.Batch1.works47 _ _ _ _ (by decide +kernel)
def bags52 : List Bag := [(92633671389852956338856788006950326282615987732512451231566067206330503711948,[8]),(108980789870415242751596221184647442685430573802955824978313020242741769072880,[10,36,88]),(115792089210356248762697446947946071893095522863849111501270640965525260206080,[16,40,55,65,80,124]),(115790322417210952336529717160220497262186272106556906860092653394915770695680,[32]),(115792089237316195417293883273301227089774477609353836086800156426807153786880,[74])]
theorem q52 : Answered 1 3 (test ⟨FX.Batch4.spec112,FX.Batch4.pool112,FX.Batch4.layout112⟩ 1 3 bags52 115792089237316195423570985008687907853269984665640564039457584007913129639935) :=
  certify (p := ⟨FX.Batch4.spec112,FX.Batch4.pool112,FX.Batch4.layout112⟩) FX.Batch4.works112 _ _ _ _ (by decide +kernel)
def bags53 : List Bag := [(3435973836,[2]),(2863311530,[14]),(4278255360,[68,100,115]),(4042322160,[18]),(4294901760,[21,46,71]),(16776960,[95,96,110])]
theorem q53 : Answered 1 3 (test ⟨Batch3.spec76,Batch3.pool76,Batch3.layout76⟩ 1 3 bags53 4294967295) :=
  certify (p := ⟨Batch3.spec76,Batch3.pool76,Batch3.layout76⟩) Batch3.works76 _ _ _ _ (by decide +kernel)
def bags54 : List Bag := [(17361641481138401520,[16]),(14757395258967641292,[13,14]),(18446744069414584320,[95,114,122,123,124]),(1085102596360827120,[27,32,45]),(18374966859414961920,[54]),(18446462603027742720,[78,99])]
theorem q54 : Answered 1 3 (test ⟨F1.Batch26.spec671,F1.Batch26.pool671,F1.Batch26.layout671⟩ 1 3 bags54 18446744073709551615) :=
  certify (p := ⟨F1.Batch26.spec671,F1.Batch26.pool671,F1.Batch26.layout671⟩) F1.Batch26.works671 _ _ _ _ (by decide +kernel)
def bags55 : List Bag := [(1431677610,[26,28,78]),(4042322160,[52,55,57,59,68]),(4278255360,[77,92,97]),(2857719210,[76,79]),(4294901760,[103])]
theorem q55 : Answered 1 3 (test ⟨FX.Batch3.spec99,FX.Batch3.pool99,FX.Batch3.layout99⟩ 1 3 bags55 4294967295) :=
  certify (p := ⟨FX.Batch3.spec99,FX.Batch3.pool99,FX.Batch3.layout99⟩) FX.Batch3.works99 _ _ _ _ (by decide +kernel)
def bags56 : List Bag := [(340277174703306882242637262502835978240,[42,43]),(272225893536750770770699685945414569164,[10,11]),(320265757102059730318470218759311257840,[17]),(340282366920938463444927863358058659840,[39,110]),(338958311018522360492699998064329424640,[26]),(20021191187377187163202045962691277040,[92])]
theorem q56 : Answered 1 3 (test ⟨FX.Batch4.spec124,FX.Batch4.pool124,FX.Batch4.layout124⟩ 1 3 bags56 340282366920938463463374607431768211455) :=
  certify (p := ⟨FX.Batch4.spec124,FX.Batch4.pool124,FX.Batch4.layout124⟩) FX.Batch4.works124 _ _ _ _ (by decide +kernel)
def bags57 : List Bag := [(226854911280625642308916404954512140970,[2]),(272225893536750770770699685945414569164,[5,9,83]),(340282366920938463444927863358058659840,[95,120,124]),(338958311018522360492699998064329424640,[53,58]),(340282366841710300967557013907638845440,[87]),(340277174703306882242637262502835978240,[98]),(5192296857325901809197342131159040,[97])]
theorem q57 : Answered 1 3 (test ⟨F1.Batch0.spec11,F1.Batch0.pool11,F1.Batch0.layout11⟩ 1 3 bags57 340282366920938463463374607431768211455) :=
  certify (p := ⟨F1.Batch0.spec11,F1.Batch0.pool11,F1.Batch0.layout11⟩) F1.Batch0.works11 _ _ _ _ (by decide +kernel)
def bags58 : List Bag := [(2863311530,[5,7,106,110]),(252702960,[6,8,16]),(3435973836,[13,38]),(2857719210,[65]),(1717986918,[43]),(16776960,[80])]
theorem q58 : Answered 1 3 (test ⟨F1.Batch2.spec69,F1.Batch2.pool69,F1.Batch2.layout69⟩ 1 3 bags58 4294967295) :=
  certify (p := ⟨F1.Batch2.spec69,F1.Batch2.pool69,F1.Batch2.layout69⟩) F1.Batch2.works69 _ _ _ _ (by decide +kernel)
def bags59 : List Bag := [(4042322160,[27,51,76,82]),(4278255360,[56,71,73]),(4294901760,[58]),(267390960,[66])]
theorem q59 : Answered 1 3 (test ⟨FX.Batch0.spec22,FX.Batch0.pool22,FX.Batch0.layout22⟩ 1 3 bags59 4294967295) :=
  certify (p := ⟨FX.Batch0.spec22,FX.Batch0.pool22,FX.Batch0.layout22⟩) FX.Batch0.works22 _ _ _ _ (by decide +kernel)
def bags60 : List Bag := [(17361641481138401520,[10,36,38]),(18446462603027742720,[20,45,70]),(12297829382473034410,[23]),(14757395258967641292,[29,94]),(3732415143318664140,[34]),(18374966859414961920,[39])]
theorem q60 : Answered 1 3 (test ⟨FX.Batch0.spec7,FX.Batch0.pool7,FX.Batch0.layout7⟩ 1 3 bags60 18446744073709551615) :=
  certify (p := ⟨FX.Batch0.spec7,FX.Batch0.pool7,FX.Batch0.layout7⟩) FX.Batch0.works7 _ _ _ _ (by decide +kernel)
def bags61 : List Bag := [(1717986918,[4,79,84]),(2863311530,[34]),(4042322160,[80,82,105]),(4294901760,[97])]
theorem q61 : Answered 1 3 (test ⟨FX.Batch3.spec92,FX.Batch3.pool92,FX.Batch3.layout92⟩ 1 3 bags61 4294967295) :=
  certify (p := ⟨FX.Batch3.spec92,FX.Batch3.pool92,FX.Batch3.layout92⟩) FX.Batch3.works92 _ _ _ _ (by decide +kernel)
def bags62 : List Bag := [(4294901760,[95,98,99]),(2863311530,[32,55,64,80]),(3435973836,[42,77])]
theorem q62 : Answered 1 3 (test ⟨FX.Batch1.spec31,FX.Batch1.pool31,FX.Batch1.layout31⟩ 1 3 bags62 4294967295) :=
  certify (p := ⟨FX.Batch1.spec31,FX.Batch1.pool31,FX.Batch1.layout31⟩) FX.Batch1.works31 _ _ _ _ (by decide +kernel)
def bags63 : List Bag := [(12297829382473034410,[7]),(17361641481138401520,[55,56,57]),(281474976645120,[38,39]),(18374966859414961920,[59,74])]
theorem q63 : Answered 1 3 (test ⟨FX.Batch2.spec57,FX.Batch2.pool57,FX.Batch2.layout57⟩ 1 3 bags63 18446744073709551615) :=
  certify (p := ⟨FX.Batch2.spec57,FX.Batch2.pool57,FX.Batch2.layout57⟩) FX.Batch2.works57 _ _ _ _ (by decide +kernel)
def bags64 : List Bag := [(18446462603027742720,[68]),(18446744069414584320,[34,114,120]),(1085102596360827120,[27]),(14757395258967641292,[22]),(12273903642954323370,[39]),(17361641481138401520,[66])]
theorem q64 : Answered 1 3 (test ⟨FX.Batch1.spec43,FX.Batch1.pool43,FX.Batch1.layout43⟩ 1 3 bags64 18446744073709551615) :=
  certify (p := ⟨FX.Batch1.spec43,FX.Batch1.pool43,FX.Batch1.layout43⟩) FX.Batch1.works43 _ _ _ _ (by decide +kernel)
def bags65 : List Bag := [(272225893536750770770699685945414569164,[26,28,76]),(320265757102059730318470218759311257840,[50]),(338958311018522360492699998064329424640,[63]),(340277174703306882242637262502835978240,[71,96])]
theorem q65 : Answered 1 3 (test ⟨FX.Batch4.spec103,FX.Batch4.pool103,FX.Batch4.layout103⟩ 1 3 bags65 340282366920938463463374607431768211455) :=
  certify (p := ⟨FX.Batch4.spec103,FX.Batch4.pool103,FX.Batch4.layout103⟩) FX.Batch4.works103 _ _ _ _ (by decide +kernel)
def bags66 : List Bag := [(226854911280625642308916404954512140970,[13]),(320265757102059730318470218759311257840,[29,54]),(80066439275514932579617554689827814460,[26]),(272225893536750770770699685945414569164,[28]),(340277174703306882242637262502835978240,[70])]
theorem q66 : Answered 1 3 (test ⟨FX.Batch4.spec105,FX.Batch4.pool105,FX.Batch4.layout105⟩ 1 3 bags66 340282366920938463463374607431768211455) :=
  certify (p := ⟨FX.Batch4.spec105,FX.Batch4.pool105,FX.Batch4.layout105⟩) FX.Batch4.works105 _ _ _ _ (by decide +kernel)
def bags67 : List Bag := [(12297829382473034410,[28,47]),(281474976645120,[80,95]),(14757395258967641292,[38]),(18446462603027742720,[77,82]),(18446744069414584320,[83])]
theorem q67 : Answered 1 3 (test ⟨FX.Batch4.spec108,FX.Batch4.pool108,FX.Batch4.layout108⟩ 1 3 bags67 18446744073709551615) :=
  certify (p := ⟨FX.Batch4.spec108,FX.Batch4.pool108,FX.Batch4.layout108⟩) FX.Batch4.works108 _ _ _ _ (by decide +kernel)
def bags68 : List Bag := [(4080,[4]),(43690,[18,110]),(61680,[51,53]),(65280,[79,89])]
theorem q68 : Answered 1 3 (test ⟨Batch5.spec118,Batch5.pool118,Batch5.layout118⟩ 1 3 bags68 65535) :=
  certify (p := ⟨Batch5.spec118,Batch5.pool118,Batch5.layout118⟩) Batch5.works118 _ _ _ _ (by decide +kernel)
def bags69 : List Bag := [(13260,[20,70]),(65280,[65,80]),(52428,[40,55])]
theorem q69 : Answered 1 3 (test ⟨F1.Batch3.spec97,F1.Batch3.pool97,F1.Batch3.layout97⟩ 1 3 bags69 65535) :=
  certify (p := ⟨F1.Batch3.spec97,F1.Batch3.pool97,F1.Batch3.layout97⟩) F1.Batch3.works97 _ _ _ _ (by decide +kernel)
def bags70 : List Bag := [(12297829382473034410,[7]),(18374966859414961920,[18]),(6510615555426900570,[79]),(1085102596360827120,[27,32]),(14757395258967641292,[48]),(18446462603027742720,[86,88])]
theorem q70 : Answered 1 3 (test ⟨FX.Batch0.spec8,FX.Batch0.pool8,FX.Batch0.layout8⟩ 1 3 bags70 18446744073709551615) :=
  certify (p := ⟨FX.Batch0.spec8,FX.Batch0.pool8,FX.Batch0.layout8⟩) FX.Batch0.works8 _ _ _ _ (by decide +kernel)
def bags71 : List Bag := [(2863311530,[22,32]),(1010580540,[17,92]),(3435973836,[27,82])]
theorem q71 : Answered 1 3 (test ⟨FX.Batch0.spec5,FX.Batch0.pool5,FX.Batch0.layout5⟩ 1 3 bags71 4294967295) :=
  certify (p := ⟨FX.Batch0.spec5,FX.Batch0.pool5,FX.Batch0.layout5⟩) FX.Batch0.works5 _ _ _ _ (by decide +kernel)
def bags72 : List Bag := [(43690,[4,11,21,92]),(52428,[13,38]),(15420,[23])]
theorem q72 : Answered 1 3 (test ⟨FX.Batch4.spec104,FX.Batch4.pool104,FX.Batch4.layout104⟩ 1 3 bags72 65535) :=
  certify (p := ⟨FX.Batch4.spec104,FX.Batch4.pool104,FX.Batch4.layout104⟩) FX.Batch4.works104 _ _ _ _ (by decide +kernel)
def bags73 : List Bag := [(61680,[56,68,74]),(65280,[50,70,71]),(4080,[58])]
theorem q73 : Answered 1 3 (test ⟨FX.Batch4.spec111,FX.Batch4.pool111,FX.Batch4.layout111⟩ 1 3 bags73 65535) :=
  certify (p := ⟨FX.Batch4.spec111,FX.Batch4.pool111,FX.Batch4.layout111⟩) FX.Batch4.works111 _ _ _ _ (by decide +kernel)
def bags74 : List Bag := [(52428,[17,42,57]),(15420,[27,52,66])]
theorem q74 : Answered 1 3 (test ⟨F1.Batch5.spec131,F1.Batch5.pool131,F1.Batch5.layout131⟩ 1 3 bags74 65535) :=
  certify (p := ⟨F1.Batch5.spec131,F1.Batch5.pool131,F1.Batch5.layout131⟩) F1.Batch5.works131 _ _ _ _ (by decide +kernel)
def bags75 : List Bag := [(4042322160,[18]),(4278255360,[46,96]),(3435973836,[32,92,109]),(4294901760,[98])]
theorem q75 : Answered 1 3 (test ⟨FX.Batch4.spec100,FX.Batch4.pool100,FX.Batch4.layout100⟩ 1 3 bags75 4294967295) :=
  certify (p := ⟨FX.Batch4.spec100,FX.Batch4.pool100,FX.Batch4.layout100⟩) FX.Batch4.works100 _ _ _ _ (by decide +kernel)
def bags76 : List Bag := [(4294901760,[2,92,122]),(4278255360,[73]),(3435973836,[50,66])]
theorem q76 : Answered 1 3 (test ⟨FX.Batch2.spec61,FX.Batch2.pool61,FX.Batch2.layout61⟩ 1 3 bags76 4294967295) :=
  certify (p := ⟨FX.Batch2.spec61,FX.Batch2.pool61,FX.Batch2.layout61⟩) FX.Batch2.works61 _ _ _ _ (by decide +kernel)
def bags77 : List Bag := [(4294901760,[110]),(2863311530,[7,22]),(4278255360,[94]),(2774181210,[78])]
theorem q77 : Answered 1 3 (test ⟨FX.Batch5.spec127,FX.Batch5.pool127,FX.Batch5.layout127⟩ 1 3 bags77 4294967295) :=
  certify (p := ⟨FX.Batch5.spec127,FX.Batch5.pool127,FX.Batch5.layout127⟩) FX.Batch5.works127 _ _ _ _ (by decide +kernel)
def bags78 : List Bag := [(52428,[2,17,22]),(43690,[4,12,56]),(15420,[94])]
theorem q78 : Answered 1 3 (test ⟨FX.Batch5.spec128,FX.Batch5.pool128,FX.Batch5.layout128⟩ 1 3 bags78 65535) :=
  certify (p := ⟨FX.Batch5.spec128,FX.Batch5.pool128,FX.Batch5.layout128⟩) FX.Batch5.works128 _ _ _ _ (by decide +kernel)
def bags79 : List Bag := [(2863311530,[88,100]),(4278255360,[56,84]),(4042322160,[68])]
theorem q79 : Answered 1 3 (test ⟨F1.Batch20.spec500,F1.Batch20.pool500,F1.Batch20.layout500⟩ 1 3 bags79 4294967295) :=
  certify (p := ⟨F1.Batch20.spec500,F1.Batch20.pool500,F1.Batch20.layout500⟩) F1.Batch20.works500 _ _ _ _ (by decide +kernel)
def bags80 : List Bag := [(272225893536750770770699685945414569164,[54]),(340282366920938463444927863358058659840,[95]),(338958311018522360492699998064329424640,[35]),(340282366841710300967557013907638845440,[74])]
theorem q80 : Answered 1 3 (test ⟨FX.Batch1.spec26,FX.Batch1.pool26,FX.Batch1.layout26⟩ 1 3 bags80 340282366920938463463374607431768211455) :=
  certify (p := ⟨FX.Batch1.spec26,FX.Batch1.pool26,FX.Batch1.layout26⟩) FX.Batch1.works26 _ _ _ _ (by decide +kernel)
def bags81 : List Bag := [(3435973836,[28,72]),(4042322160,[58]),(4278255360,[89])]
theorem q81 : Answered 1 3 (test ⟨FX.Batch0.spec1,FX.Batch0.pool1,FX.Batch0.layout1⟩ 1 3 bags81 4294967295) :=
  certify (p := ⟨FX.Batch0.spec1,FX.Batch0.pool1,FX.Batch0.layout1⟩) FX.Batch0.works1 _ _ _ _ (by decide +kernel)
def bags82 : List Bag := [(14757395258967641292,[10]),(3689348817318890700,[11,36]),(18446744069414584320,[88])]
theorem q82 : Answered 1 3 (test ⟨FX.Batch1.spec41,FX.Batch1.pool41,FX.Batch1.layout41⟩ 1 3 bags82 18446744073709551615) :=
  certify (p := ⟨FX.Batch1.spec41,FX.Batch1.pool41,FX.Batch1.layout41⟩) FX.Batch1.works41 _ _ _ _ (by decide +kernel)
theorem q83 : Cert base (112 :: 41 :: before) (masks2[14]) := checked2 _ (List.getElem_mem (by decide))
theorem q84 : Cert base (112 :: 41 :: before) (masks7[15]) := checked7 _ (List.getElem_mem (by decide))
def bags85 : List Bag := [(136112946768375385385349842972707284582,[7]),(226854911280625642308916404954512140970,[10,11]),(272225893536750770770699685945414569164,[17])]
theorem q85 : Answered 1 3 (test ⟨Batch5.spec106,Batch5.pool106,Batch5.layout106⟩ 1 3 bags85 340282366920938463463374607431768211455) :=
  certify (p := ⟨Batch5.spec106,Batch5.pool106,Batch5.layout106⟩) Batch5.works106 _ _ _ _ (by decide +kernel)
def bags86 : List Bag := [(1717986918,[59]),(4278255360,[42]),(4294901760,[50]),(859032780,[74])]
theorem q86 : Answered 1 3 (test ⟨F1.Batch6.spec168,F1.Batch6.pool168,F1.Batch6.layout168⟩ 1 3 bags86 4294967295) :=
  certify (p := ⟨F1.Batch6.spec168,F1.Batch6.pool168,F1.Batch6.layout168⟩) F1.Batch6.works168 _ _ _ _ (by decide +kernel)
def bags87 : List Bag := [(14757395258967641292,[4]),(7378697629483820646,[36]),(18374966859414961920,[42])]
theorem q87 : Answered 1 3 (test ⟨F1.Batch14.spec360,F1.Batch14.pool360,F1.Batch14.layout360⟩ 1 3 bags87 18446744073709551615) :=
  certify (p := ⟨F1.Batch14.spec360,F1.Batch14.pool360,F1.Batch14.layout360⟩) F1.Batch14.works360 _ _ _ _ (by decide +kernel)
def bags88 : List Bag := [(338958311018522360492699998064329424640,[14,86]),(68850906925637354475079687106816914380,[38])]
theorem q88 : Answered 1 3 (test ⟨F1.Batch18.spec472,F1.Batch18.pool472,F1.Batch18.layout472⟩ 1 3 bags88 340282366920938463463374607431768211455) :=
  certify (p := ⟨F1.Batch18.spec472,F1.Batch18.pool472,F1.Batch18.layout472⟩) F1.Batch18.works472 _ _ _ _ (by decide +kernel)
def bags89 : List Bag := [(18446462603027742720,[83]),(18374966859414961920,[58,74]),(17361641481138401520,[40])]
theorem q89 : Answered 1 3 (test ⟨F1.Batch26.spec650,F1.Batch26.pool650,F1.Batch26.layout650⟩ 1 3 bags89 18446744073709551615) :=
  certify (p := ⟨F1.Batch26.spec650,F1.Batch26.pool650,F1.Batch26.layout650⟩) F1.Batch26.works650 _ _ _ _ (by decide +kernel)
def bags90 : List Bag := [(2863311530,[5]),(3435973836,[86]),(4278255360,[51]),(4294901760,[76])]
theorem q90 : Answered 1 3 (test ⟨FX.Batch2.spec62,FX.Batch2.pool62,FX.Batch2.layout62⟩ 1 3 bags90 4294967295) :=
  certify (p := ⟨FX.Batch2.spec62,FX.Batch2.pool62,FX.Batch2.layout62⟩) FX.Batch2.works62 _ _ _ _ (by decide +kernel)
def bags91 : List Bag := [(3435973836,[34]),(4042322160,[58]),(1437226410,[88])]
theorem q91 : Answered 1 3 (test ⟨FX.Batch1.spec37,FX.Batch1.pool37,FX.Batch1.layout37⟩ 1 3 bags91 4294967295) :=
  certify (p := ⟨FX.Batch1.spec37,FX.Batch1.pool37,FX.Batch1.layout37⟩) FX.Batch1.works37 _ _ _ _ (by decide +kernel)
def bags92 : List Bag := [(43690,[56]),(52428,[54,66]),(26214,[63])]
theorem q92 : Answered 1 3 (test ⟨FX.Batch1.spec46,FX.Batch1.pool46,FX.Batch1.layout46⟩ 1 3 bags92 65535) :=
  certify (p := ⟨FX.Batch1.spec46,FX.Batch1.pool46,FX.Batch1.layout46⟩) FX.Batch1.works46 _ _ _ _ (by decide +kernel)
def bags93 : List Bag := [(115341536360906404779899502576747487978354537254490211650198994186870666100480,[2,92]),(108980789870415242751596221184647442685430573802955824978313020242741769072880,[22]),(115790322417210952336529717160220497262186272106556906860092653394915770695680,[47])]
theorem q93 : Answered 1 3 (test ⟨FX.Batch4.spec114,FX.Batch4.pool114,FX.Batch4.layout114⟩ 1 3 bags93 115792089237316195423570985008687907853269984665640564039457584007913129639935) :=
  certify (p := ⟨FX.Batch4.spec114,FX.Batch4.pool114,FX.Batch4.layout114⟩) FX.Batch4.works114 _ _ _ _ (by decide +kernel)
def bags94 : List Bag := [(320265757102059730318470218759311257840,[22]),(340277174703306882242637262502835978240,[55]),(338958311018522360492699998064329424640,[56]),(340282366841710300967557013907638845440,[58])]
theorem q94 : Answered 1 3 (test ⟨FX.Batch4.spec118,FX.Batch4.pool118,FX.Batch4.layout118⟩ 1 3 bags94 340282366920938463463374607431768211455) :=
  certify (p := ⟨FX.Batch4.spec118,FX.Batch4.pool118,FX.Batch4.layout118⟩) FX.Batch4.works118 _ _ _ _ (by decide +kernel)
theorem q95 : Cert base (112 :: 41 :: before) (masks0[0]) := checked0 _ (List.getElem_mem (by decide))
def bags96 : List Bag := [(4294901760,[100]),(4278255360,[98])]
theorem q96 : Answered 1 3 (test ⟨Batch2.spec54,Batch2.pool54,Batch2.layout54⟩ 1 3 bags96 4294967295) :=
  certify (p := ⟨Batch2.spec54,Batch2.pool54,Batch2.layout54⟩) Batch2.works54 _ _ _ _ (by decide +kernel)
def bags97 : List Bag := [(1437226410,[16]),(869020620,[11])]
theorem q97 : Answered 1 3 (test ⟨Batch5.spec116,Batch5.pool116,Batch5.layout116⟩ 1 3 bags97 4294967295) :=
  certify (p := ⟨Batch5.spec116,Batch5.pool116,Batch5.layout116⟩) Batch5.works116 _ _ _ _ (by decide +kernel)
def bags98 : List Bag := [(281474976645120,[7]),(14757395258967641292,[28])]
theorem q98 : Answered 1 3 (test ⟨F1.Batch2.spec57,F1.Batch2.pool57,F1.Batch2.layout57⟩ 1 3 bags98 18446744073709551615) :=
  certify (p := ⟨F1.Batch2.spec57,F1.Batch2.pool57,F1.Batch2.layout57⟩) F1.Batch2.works57 _ _ _ _ (by decide +kernel)
def bags99 : List Bag := [(115792089237316195423570985008687907852929702298719625575994209400481361428480,[123]),(115792089210356248762697446947946071893095522863849111501270640965525260206080,[50])]
theorem q99 : Answered 1 3 (test ⟨F1.Batch8.spec203,F1.Batch8.pool203,F1.Batch8.layout203⟩ 1 3 bags99 115792089237316195423570985008687907853269984665640564039457584007913129639935) :=
  certify (p := ⟨F1.Batch8.spec203,F1.Batch8.pool203,F1.Batch8.layout203⟩) F1.Batch8.works203 _ _ _ _ (by decide +kernel)
def bags100 : List Bag := [(3435973836,[14]),(4278255360,[86])]
theorem q100 : Answered 1 3 (test ⟨F1.Batch15.spec398,F1.Batch15.pool398,F1.Batch15.layout398⟩ 1 3 bags100 4294967295) :=
  certify (p := ⟨F1.Batch15.spec398,F1.Batch15.pool398,F1.Batch15.layout398⟩) F1.Batch15.works398 _ _ _ _ (by decide +kernel)
def bags101 : List Bag := [(340282366841710300967557013907638845440,[76]),(320265757102059730318470218759311257840,[46])]
theorem q101 : Answered 1 3 (test ⟨FX.Batch0.spec11,FX.Batch0.pool11,FX.Batch0.layout11⟩ 1 3 bags101 340282366920938463463374607431768211455) :=
  certify (p := ⟨FX.Batch0.spec11,FX.Batch0.pool11,FX.Batch0.layout11⟩) FX.Batch0.works11 _ _ _ _ (by decide +kernel)
def bags102 : List Bag := [(12297829382473034410,[32]),(1085102596360827120,[38])]
theorem q102 : Answered 1 3 (test ⟨FX.Batch1.spec35,FX.Batch1.pool35,FX.Batch1.layout35⟩ 1 3 bags102 18446744073709551615) :=
  certify (p := ⟨FX.Batch1.spec35,FX.Batch1.pool35,FX.Batch1.layout35⟩) FX.Batch1.works35 _ _ _ _ (by decide +kernel)

theorem solved : Safe (On [3,1,31,62,104]) (On [41,24,91,33,0]) :=
  finish (merge (merge (merge (merge (merge (merge q0 (merge q1 q2)) (merge q3 (merge q4 q5))) (merge (merge q6 (merge q7 q8)) (merge q9 (merge q10 q11)))) (merge (merge (merge q12 (merge q13 q14)) (merge q15 (merge q16 q17))) (merge (merge q18 (merge q19 q20)) (merge (merge q21 q22) (merge q23 q24))))) (merge (merge (merge (merge q25 (merge q26 q27)) (merge q28 (merge q29 q30))) (merge (merge q31 (merge q32 q33)) (merge (merge q34 q35) (merge q36 q37)))) (merge (merge (merge q38 (merge q39 q40)) (merge q41 (merge q42 q43))) (merge (merge q44 (merge q45 q46)) (merge (merge q47 q48) (merge q49 q50)))))) (merge (merge (merge (merge (merge q51 (merge q52 q53)) (merge q54 (merge q55 q56))) (merge (merge q57 (merge q58 q59)) (merge (merge q60 q61) (merge q62 q63)))) (merge (merge (merge q64 (merge q65 q66)) (merge q67 (merge q68 q69))) (merge (merge q70 (merge q71 q72)) (merge (merge q73 q74) (merge q75 q76))))) (merge (merge (merge (merge q77 (merge q78 q79)) (merge q80 (merge q81 q82))) (merge (merge (rect q83 1 3) (merge (rect q84 1 3) q85)) (merge (merge q86 q87) (merge q88 q89)))) (merge (merge (merge q90 (merge q91 q92)) (merge q93 (merge q94 (rect q95 1 3)))) (merge (merge q96 (merge q97 q98)) (merge (merge q99 q100) (merge q101 q102))))))) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

end Cube5.Network.Pairs.Row1_3
#print axioms Cube5.Network.Pairs.Row1_3.solved

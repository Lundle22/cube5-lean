import Cube5.NetworkF1Pack0
import Cube5.NetworkF1Pack11
import Cube5.NetworkF1Pack13
import Cube5.NetworkF1Pack19
import Cube5.NetworkF1Pack2
import Cube5.NetworkF1Pack29
import Cube5.NetworkF1Pack3
import Cube5.NetworkF1Pack33
import Cube5.NetworkF1Pack4
import Cube5.NetworkF1Pack5
import Cube5.NetworkF1Pack6
import Cube5.NetworkF1Pack8
import Cube5.NetworkFXPack0
import Cube5.NetworkFXPack1
import Cube5.NetworkFXPack2
import Cube5.NetworkFXPack3
import Cube5.NetworkFXPack4
import Cube5.NetworkFXPack5
import Cube5.NetworkFinish
import Cube5.NetworkPack1
import Cube5.NetworkPack4
import Cube5.NetworkPack5
import Cube5.NetworkPack8
import Cube5.QuadGroup1
import Cube5.QuadGroup2

noncomputable section
namespace Cube5.Network.Pairs.Row15_111
open QuadMask CenterTriangle.Sharp.Seat
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

def bags0 : List Bag := [(4278255360,[1,3,11,16,20,21,23,70,73,96,98,99]),(4294901760,[5,6,9,53,81,103,106,107,108,113]),(2863311530,[17,25,27,37,42,47,48,49,114,117,118,119]),(4042322160,[18,43,75,87,93]),(1437226410,[19]),(16776960,[58,63]),(859032780,[110,116,120,121,123])]
theorem q0 : Answered 15 111 (test ⟨FX.Batch4.spec109,FX.Batch4.pool109,FX.Batch4.layout109⟩ 15 111 bags0 4294967295) :=
  certify (p := ⟨FX.Batch4.spec109,FX.Batch4.pool109,FX.Batch4.layout109⟩) FX.Batch4.works109 _ _ _ _ (by decide +kernel)
def bags1 : List Bag := [(2863311530,[1,16,21]),(3435973836,[2]),(4278255360,[3,6,8,18,23,37,43,49,81,93,106,107,108]),(4042322160,[4,29,52,54,57,67,76]),(1515870810,[12,20,25,26,28,101,116,117,118,121]),(267390960,[39,61,63,64,114]),(4294901760,[45,70,85,90,95,98,120,122,123])]
theorem q1 : Answered 15 111 (test ⟨F1.Batch3.spec77,F1.Batch3.pool77,F1.Batch3.layout77⟩ 15 111 bags1 4294967295) :=
  certify (p := ⟨F1.Batch3.spec77,F1.Batch3.pool77,F1.Batch3.layout77⟩) F1.Batch3.works77 _ _ _ _ (by decide +kernel)
def bags2 : List Bag := [(18374966859414961920,[1,21,25,30,37,46,48,49,60,61,64,100,101,102,121]),(18446462603027742720,[7,9,34,39,44,73,94,96,98,117,118,119,123]),(12297829382473034410,[12,17,18,19,22]),(1148435428713435120,[27,77]),(17361641481138401520,[52,72]),(14757395258967641292,[56,81,106]),(72056494543077120,[89,114]),(14714328927833961420,[107,108]),(18446744069414584320,[120])]
theorem q2 : Answered 15 111 (test ⟨FX.Batch4.spec117,FX.Batch4.pool117,FX.Batch4.layout117⟩ 15 111 bags2 18446744073709551615) :=
  certify (p := ⟨FX.Batch4.spec117,FX.Batch4.pool117,FX.Batch4.layout117⟩) FX.Batch4.works117 _ _ _ _ (by decide +kernel)
def bags3 : List Bag := [(65280,[1,16,21,76,96,97,98,101]),(52428,[8,12,13,20,30,40,45,47,48,120]),(61680,[9,59,80,83,84,90,95]),(49980,[18,19]),(4080,[25,26,28,37,38,49,87,88,99,113]),(23130,[65,68,69]),(39270,[109,114,119])]
theorem q3 : Answered 15 111 (test ⟨FX.Batch1.spec49,FX.Batch1.pool49,FX.Batch1.layout49⟩ 15 111 bags3 65535) :=
  certify (p := ⟨FX.Batch1.spec49,FX.Batch1.pool49,FX.Batch1.layout49⟩) FX.Batch1.works49 _ _ _ _ (by decide +kernel)
def bags4 : List Bag := [(16776960,[3,18,23,25,43,48,102,117,118]),(4278255360,[5,6,9,30,57,67,72,81,100,105,106,107,115]),(1437226410,[11,13,14,20,50,55,60,64]),(2863311530,[35,40,45,65,75,80,90,93,99]),(4042322160,[74])]
theorem q4 : Answered 15 111 (test ⟨FX.Batch4.spec106,FX.Batch4.pool106,FX.Batch4.layout106⟩ 15 111 bags4 4294967295) :=
  certify (p := ⟨FX.Batch4.spec106,FX.Batch4.pool106,FX.Batch4.layout106⟩) FX.Batch4.works106 _ _ _ _ (by decide +kernel)
def bags5 : List Bag := [(18374966859414961920,[1,26,76]),(12297829382473034410,[6,8,11,12,21,81,106]),(14757395258967641292,[10,20,63,105,110,113,120,122,123]),(18446462603027742720,[17,72,74,92,97,115,116,117]),(18446744069414584320,[19,50,59,60,61,64,69,94]),(17361641481138401520,[25,28,29,34,37,44,49]),(7378697629483820646,[107,108])]
theorem q5 : Answered 15 111 (test ⟨FX.Batch5.spec125,FX.Batch5.pool125,FX.Batch5.layout125⟩ 15 111 bags5 18446744073709551615) :=
  certify (p := ⟨FX.Batch5.spec125,FX.Batch5.pool125,FX.Batch5.layout125⟩) FX.Batch5.works125 _ _ _ _ (by decide +kernel)
def bags6 : List Bag := [(3435973836,[1,11,13,14,21,46,48,79,89,96]),(1717986918,[3]),(2863311530,[5,8,9,30,83,105,107,108,109]),(4278255360,[20,70,75,87,95]),(4042322160,[22,57,67,72,82,101,102,103]),(4294901760,[93,113,114,116,117,118,119,120,123,124])]
theorem q6 : Answered 15 111 (test ⟨F1.Batch6.spec167,F1.Batch6.pool167,F1.Batch6.layout167⟩ 15 111 bags6 4294967295) :=
  certify (p := ⟨F1.Batch6.spec167,F1.Batch6.pool167,F1.Batch6.layout167⟩) F1.Batch6.works167 _ _ _ _ (by decide +kernel)
def bags7 : List Bag := [(1010580540,[1,11,21,25,29,37,44,46,49,96]),(2774181210,[3,78]),(4278255360,[9,34,53,54,59,69]),(2863311530,[13,23,113]),(16776960,[19]),(3435973836,[35,40,45,60,61,64,70,85]),(1515870810,[43,93,98,101,102,103,108,116,118,121,123]),(4294901760,[94,115,117,119])]
theorem q7 : Answered 15 111 (test ⟨FX.Batch3.spec89,FX.Batch3.pool89,FX.Batch3.layout89⟩ 15 111 bags7 4294967295) :=
  certify (p := ⟨FX.Batch3.spec89,FX.Batch3.pool89,FX.Batch3.layout89⟩) FX.Batch3.works89 _ _ _ _ (by decide +kernel)
def bags8 : List Bag := [(43690,[1,4,6,8,11,12,16,21,26,28,54,78,79,81,94,106,107,108]),(65280,[7,32,37,52,55,57,60,61,64,65,70,72,73,83,85,90,115]),(52428,[19,34,44,119]),(23130,[67]),(21930,[82,84]),(15420,[117,118])]
theorem q8 : Answered 15 111 (test ⟨FX.Batch3.spec75,FX.Batch3.pool75,FX.Batch3.layout75⟩ 15 111 bags8 65535) :=
  certify (p := ⟨FX.Batch3.spec75,FX.Batch3.pool75,FX.Batch3.layout75⟩) FX.Batch3.works75 _ _ _ _ (by decide +kernel)
def bags9 : List Bag := [(12297829382473034410,[2,32,122]),(14757395258967641292,[7,100,101,102]),(6510615555426900570,[8,12,20,70]),(18446462603027742720,[18,43,49,108,113,116,117,118]),(4340410370284600380,[22,82,92]),(18374966859414961920,[26,28,51,53,76]),(18446744069414584320,[54,59,60,61,64,69,79,85,88,89,99])]
theorem q9 : Answered 15 111 (test ⟨FX.Batch0.spec0,FX.Batch0.pool0,FX.Batch0.layout0⟩ 15 111 bags9 18446744073709551615) :=
  certify (p := ⟨FX.Batch0.spec0,FX.Batch0.pool0,FX.Batch0.layout0⟩) FX.Batch0.works0 _ _ _ _ (by decide +kernel)
def bags10 : List Bag := [(320265757102059730318470218759311257840,[1,6,21,81,106,107,108]),(340282366920938463444927863358058659840,[3,43,75,93,99,103,113,118]),(340277174703306882242637262502835978240,[5,55]),(20021191187377187163202045962691277040,[8,9,16,18,23]),(226854911280625642308916404954512140970,[10]),(1324055902416102988977799012559159040,[37]),(338958311018522360492699998064329424640,[47,49]),(68056473431724590190165477600831261900,[53,54,59,67,68,69,73,117]),(340282366841710300967557013907638845440,[77,87,92]),(272225893489213873262141083391865179340,[105,115,116,120])]
theorem q10 : Answered 15 111 (test ⟨F1.Batch4.spec108,F1.Batch4.pool108,F1.Batch4.layout108⟩ 15 111 bags10 340282366920938463463374607431768211455) :=
  certify (p := ⟨F1.Batch4.spec108,F1.Batch4.pool108,F1.Batch4.layout108⟩) F1.Batch4.works108 _ _ _ _ (by decide +kernel)
def bags11 : List Bag := [(7378697629483820646,[1,3,5,8,9,16,21]),(71777218556133120,[11,35,36]),(14757395258967641292,[19,69]),(18446462603027742720,[34,64,75,79,87,89,94,114]),(3689517697150995660,[44]),(17361641481138401520,[50,51,53,55,65]),(4340410370284600380,[52,57,67,107]),(72056494543077120,[60,63]),(18374966859414961920,[61,71])]
theorem q11 : Answered 15 111 (test ⟨FX.Batch0.spec6,FX.Batch0.pool6,FX.Batch0.layout6⟩ 15 111 bags11 18446744073709551615) :=
  certify (p := ⟨FX.Batch0.spec6,FX.Batch0.pool6,FX.Batch0.layout6⟩) FX.Batch0.works6 _ _ _ _ (by decide +kernel)
def bags12 : List Bag := [(17361641481138401520,[2,25,26,27,30,80]),(18374966859414961920,[23,37,43,45,46,48,49,68,81,83,84,93,98,108,113,116,117,120,123]),(12297829382473034410,[4,29,75,79,94,96,99]),(14757395258967641292,[14]),(6172840429334713770,[19,34,44,87,95,119]),(18446462603027742720,[61,63,64]),(6510615555426900570,[85])]
theorem q12 : Answered 15 111 (test ⟨Batch5.spec113,Batch5.pool113,Batch5.layout113⟩ 15 111 bags12 18446744073709551615) :=
  certify (p := ⟨Batch5.spec113,Batch5.pool113,Batch5.layout113⟩) Batch5.works113 _ _ _ _ (by decide +kernel)
def bags13 : List Bag := [(4294901760,[5,30,40,57,67,72,90,107,109,114,115,117,119]),(1431677610,[6,9,81,106]),(2863311530,[7,17,32,42,92]),(859032780,[19]),(3435973836,[54,59,69]),(4042322160,[70,75,79,85,87,95,96,97,99])]
theorem q13 : Answered 15 111 (test ⟨FX.Batch0.spec21,FX.Batch0.pool21,FX.Batch0.layout21⟩ 15 111 bags13 4294967295) :=
  certify (p := ⟨FX.Batch0.spec21,FX.Batch0.pool21,FX.Batch0.layout21⟩) FX.Batch0.works21 _ _ _ _ (by decide +kernel)
def bags14 : List Bag := [(1766820105243093318178024834441792323898330994954864297175246224087777280,[1,11,21]),(23158417863639207081238319838182683146758674014202984330803682627015347588300,[3,13,75,77,78,90,113]),(115341536360906404779899502576747487978354537254490211650198994186870666100480,[19,34,39,44,59,94]),(77194726158210796949047323339125271902179989777093709359638389338608753093290,[36,61,86]),(115790322417210952336529717160220497262186272106556906860092653394915770695680,[40,45,46,48,96,123]),(92633671389852956338856788006950326282615987732512451231566067206330503711948,[53]),(108980789870415242751596221184647442685430573802955824978313020242741769072880,[66]),(115792089210356248762697446947946071893095522863849111501270640965525260206080,[101,102,103,108,118]),(26959946667150639793205513449688727755512687752338553799036926689280,[117,119]),(115792089237316195423570985008687907852929702298719625575994209400481361428480,[122])]
theorem q14 : Answered 15 111 (test ⟨FX.Batch2.spec59,FX.Batch2.pool59,FX.Batch2.layout59⟩ 15 111 bags14 115792089237316195423570985008687907853269984665640564039457584007913129639935) :=
  certify (p := ⟨FX.Batch2.spec59,FX.Batch2.pool59,FX.Batch2.layout59⟩) FX.Batch2.works59 _ _ _ _ (by decide +kernel)
def bags15 : List Bag := [(14757395258967641292,[3,13,17,18,19,50,51,54,63,64,68,69,74,113,117]),(12297829382473034410,[25,26,28,30,37,40,48,49]),(17361641481138401520,[58]),(18374966859414961920,[80,81,82,85,90,97]),(18446744069414584320,[84,109,114,124]),(11053691001366813030,[116,119])]
theorem q15 : Answered 15 111 (test ⟨FX.Batch1.spec36,FX.Batch1.pool36,FX.Batch1.layout36⟩ 15 111 bags15 18446744073709551615) :=
  certify (p := ⟨FX.Batch1.spec36,FX.Batch1.pool36,FX.Batch1.layout36⟩) FX.Batch1.works36 _ _ _ _ (by decide +kernel)
def bags16 : List Bag := [(3284352060,[3,23]),(2863311530,[5,7,9,25,30,57,67,72,85,105,106,107,110,115]),(252702960,[6,8,12,16,18,21]),(3435973836,[13,37,38,39,61,63,64]),(4042322160,[69]),(1717986918,[43,49,93,108,113,118]),(2779077210,[56,81]),(16776960,[75,80,87,90,99]),(4278255360,[77])]
theorem q16 : Answered 15 111 (test ⟨F1.Batch2.spec69,F1.Batch2.pool69,F1.Batch2.layout69⟩ 15 111 bags16 4294967295) :=
  certify (p := ⟨F1.Batch2.spec69,F1.Batch2.pool69,F1.Batch2.layout69⟩) F1.Batch2.works69 _ _ _ _ (by decide +kernel)
def bags17 : List Bag := [(2863311530,[6,71,81,87,99,106,107,109]),(3435973836,[2,32,110,120,121,122]),(4294901760,[3,9,42,52,53,55,57,58,59,65,67,69,92]),(1431677610,[5,75,77,78,83,93]),(4278255360,[22])]
theorem q17 : Answered 15 111 (test ⟨FX.Batch3.spec78,FX.Batch3.pool78,FX.Batch3.layout78⟩ 15 111 bags17 4294967295) :=
  certify (p := ⟨FX.Batch3.spec78,FX.Batch3.pool78,FX.Batch3.layout78⟩) FX.Batch3.works78 _ _ _ _ (by decide +kernel)
def bags18 : List Bag := [(2863311530,[4,34,44]),(2857719210,[6,53,56,58,71,106]),(1717986918,[10,11,12,69]),(4042322160,[20,30,45,95]),(1431677610,[26,51,76,79,84,99]),(1437226410,[28]),(4278255360,[52,65,66,67,72])]
theorem q18 : Answered 15 111 (test ⟨FX.Batch1.spec40,FX.Batch1.pool40,FX.Batch1.layout40⟩ 15 111 bags18 4294967295) :=
  certify (p := ⟨FX.Batch1.spec40,FX.Batch1.pool40,FX.Batch1.layout40⟩) FX.Batch1.works40 _ _ _ _ (by decide +kernel)
def bags19 : List Bag := [(869020620,[3,16,20,22,23,70]),(4042322160,[10,36,85,88,89]),(16776960,[18,43,87,93,113]),(3435973836,[25,37,46,47,49,96,121]),(4278255360,[48,97,98,99,116,123]),(267390960,[75,79,84])]
theorem q19 : Answered 15 111 (test ⟨FX.Batch0.spec13,FX.Batch0.pool13,FX.Batch0.layout13⟩ 15 111 bags19 4294967295) :=
  certify (p := ⟨FX.Batch0.spec13,FX.Batch0.pool13,FX.Batch0.layout13⟩) FX.Batch0.works13 _ _ _ _ (by decide +kernel)
def bags20 : List Bag := [(4278255360,[1,2,5,6,7,17,21,57,67,72,81,87,106,107,109,114,119]),(4042322160,[3,23,102,103,108,113]),(2863311530,[10,12,25,35,60,61,63,71]),(3425907660,[37,43,49,117,118]),(3435973836,[100]),(1010580540,[101,116]),(4294901760,[120])]
theorem q20 : Answered 15 111 (test ⟨FX.Batch3.spec79,FX.Batch3.pool79,FX.Batch3.layout79⟩ 15 111 bags20 4294967295) :=
  certify (p := ⟨FX.Batch3.spec79,FX.Batch3.pool79,FX.Batch3.layout79⟩) FX.Batch3.works79 _ _ _ _ (by decide +kernel)
def bags21 : List Bag := [(3435973836,[2,7,92,122]),(3425907660,[22,82,83,84]),(859032780,[25,32,42,47,49]),(869020620,[27,52]),(4278255360,[55,100,101,102,105,120]),(4294901760,[65,67,90,95,115,116]),(2863311530,[73])]
theorem q21 : Answered 15 111 (test ⟨FX.Batch1.spec39,FX.Batch1.pool39,FX.Batch1.layout39⟩ 15 111 bags21 4294967295) :=
  certify (p := ⟨FX.Batch1.spec39,FX.Batch1.pool39,FX.Batch1.layout39⟩) FX.Batch1.works39 _ _ _ _ (by decide +kernel)
def bags22 : List Bag := [(2863311530,[7,8,12,22]),(3435973836,[14,19,44,86,105,107,110,115,116,124]),(4042322160,[25,30,37,39,40,45,46,49,71,96]),(4294901760,[48,88,89,98,123]),(1010580540,[55,80])]
theorem q22 : Answered 15 111 (test ⟨F1.Batch13.spec325,F1.Batch13.pool325,F1.Batch13.layout325⟩ 15 111 bags22 4294967295) :=
  certify (p := ⟨F1.Batch13.spec325,F1.Batch13.pool325,F1.Batch13.layout325⟩) F1.Batch13.works325 _ _ _ _ (by decide +kernel)
def bags23 : List Bag := [(12297829382473034410,[2]),(1085102596360827120,[13,88]),(281474976645120,[5,9,57,67,72,79,83,89,97,107,109,114,119,122,124]),(17361641481138401520,[38,85,86,87,110]),(14757395258967641292,[70]),(18446744069414584320,[103,123])]
theorem q23 : Answered 15 111 (test ⟨FX.Batch0.spec10,FX.Batch0.pool10,FX.Batch0.layout10⟩ 15 111 bags23 18446744073709551615) :=
  certify (p := ⟨FX.Batch0.spec10,FX.Batch0.pool10,FX.Batch0.layout10⟩) FX.Batch0.works10 _ _ _ _ (by decide +kernel)
def bags24 : List Bag := [(12297829382473034410,[1,26,27,28,52,67,72,78]),(6510615555426900570,[6,21]),(12297735557480819370,[17,42]),(18446462603027742720,[36,85,88,114,119,124]),(14757395258967641292,[32]),(7378697629483820646,[37,47]),(18374966859414961920,[46,48]),(71777218556133120,[71]),(281474976645120,[118])]
theorem q24 : Answered 15 111 (test ⟨FX.Batch3.spec77,FX.Batch3.pool77,FX.Batch3.layout77⟩ 15 111 bags24 18446744073709551615) :=
  certify (p := ⟨FX.Batch3.spec77,FX.Batch3.pool77,FX.Batch3.layout77⟩) FX.Batch3.works77 _ _ _ _ (by decide +kernel)
def bags25 : List Bag := [(7378697629483820646,[10,55,60]),(12297829382473034410,[11,16,20,21,51,58,61,66,70,71,73]),(4340410370284600380,[23]),(17361641481138401520,[25,43,93]),(18446744069414584320,[27,77,102]),(14757395258967641292,[64,65,68,69]),(18374966859414961920,[97]),(18446462603027742720,[100])]
theorem q25 : Answered 15 111 (test ⟨FX.Batch2.spec65,FX.Batch2.pool65,FX.Batch2.layout65⟩ 15 111 bags25 18446744073709551615) :=
  certify (p := ⟨FX.Batch2.spec65,FX.Batch2.pool65,FX.Batch2.layout65⟩) FX.Batch2.works65 _ _ _ _ (by decide +kernel)
def bags26 : List Bag := [(4042322160,[14,38,110]),(1010580540,[27,28,37,39]),(3435973836,[35,40]),(4278255360,[50,52,58,65,70,72,73,77,102]),(869020620,[80,90,115,116])]
theorem q26 : Answered 15 111 (test ⟨FX.Batch2.spec66,FX.Batch2.pool66,FX.Batch2.layout66⟩ 15 111 bags26 4294967295) :=
  certify (p := ⟨FX.Batch2.spec66,FX.Batch2.pool66,FX.Batch2.layout66⟩) FX.Batch2.works66 _ _ _ _ (by decide +kernel)
def bags27 : List Bag := [(2863311530,[2]),(4042322160,[5,9,23,59,69,79,84,89]),(3435973836,[4,12,94,124]),(4278255360,[36,75,87,88,93,99,109,114,118]),(1010580540,[29,34,43,54]),(869020620,[44]),(16776960,[60,61])]
theorem q27 : Answered 15 111 (test ⟨FX.Batch0.spec3,FX.Batch0.pool3,FX.Batch0.layout3⟩ 15 111 bags27 4294967295) :=
  certify (p := ⟨FX.Batch0.spec3,FX.Batch0.pool3,FX.Batch0.layout3⟩) FX.Batch0.works3 _ _ _ _ (by decide +kernel)
def bags28 : List Bag := [(43690,[51,76,77]),(26214,[4,29,34,44,53,54,59]),(15420,[6,8,81,106,113]),(61680,[11,35,60,61,86,110]),(52428,[26,27,28,42,52,102,115,116])]
theorem q28 : Answered 15 111 (test ⟨FX.Batch0.spec18,FX.Batch0.pool18,FX.Batch0.layout18⟩ 15 111 bags28 65535) :=
  certify (p := ⟨FX.Batch0.spec18,FX.Batch0.pool18,FX.Batch0.layout18⟩) FX.Batch0.works18 _ _ _ _ (by decide +kernel)
def bags29 : List Bag := [(7378697629483820646,[1,11,51,60,61,66]),(12297829382473034410,[10]),(6510615555426900570,[13]),(17361641481138401520,[14]),(18446744069414584320,[21,48,53,63,71,73,78,96,97,121,122,123]),(12297735557480819370,[56]),(18374966859414961920,[107]),(18446462603027742720,[116])]
theorem q29 : Answered 15 111 (test ⟨FX.Batch2.spec67,FX.Batch2.pool67,FX.Batch2.layout67⟩ 15 111 bags29 18446744073709551615) :=
  certify (p := ⟨FX.Batch2.spec67,FX.Batch2.pool67,FX.Batch2.layout67⟩) FX.Batch2.works67 _ _ _ _ (by decide +kernel)
def bags30 : List Bag := [(52428,[22,32,47,52,57,97,120,121,122]),(61680,[12,20,30,35,45,60,61,64,72,85,87,90,110]),(42330,[25,26,28,76,101]),(21930,[40,116]),(65280,[65,68])]
theorem q30 : Answered 15 111 (test ⟨FX.Batch5.spec129,FX.Batch5.pool129,FX.Batch5.layout129⟩ 15 111 bags30 65535) :=
  certify (p := ⟨FX.Batch5.spec129,FX.Batch5.pool129,FX.Batch5.layout129⟩) FX.Batch5.works129 _ _ _ _ (by decide +kernel)
def bags31 : List Bag := [(17361641481138401520,[5,30,52,57,59,105,109]),(18446744069414584320,[26,51,60,61,64,92,100,117,121]),(12297829382473034410,[38,39]),(14757395258967641292,[48]),(18446462603027742720,[53,78,97,98]),(6172840429334713770,[94,119]),(1085102596360827120,[115,120])]
theorem q31 : Answered 15 111 (test ⟨F1.Batch0.spec16,F1.Batch0.pool16,F1.Batch0.layout16⟩ 15 111 bags31 18446744073709551615) :=
  certify (p := ⟨F1.Batch0.spec16,F1.Batch0.pool16,F1.Batch0.layout16⟩) F1.Batch0.works16 _ _ _ _ (by decide +kernel)
def bags32 : List Bag := [(3275539260,[1,11]),(1010580540,[4,12,16]),(4042322160,[8,9,18,43,93]),(4278255360,[46,56,66,71]),(2863311530,[32]),(4294901760,[35,37,82,85,87,105,110,115]),(252702960,[96,98,99])]
theorem q32 : Answered 15 111 (test ⟨FX.Batch3.spec93,FX.Batch3.pool93,FX.Batch3.layout93⟩ 15 111 bags32 4294967295) :=
  certify (p := ⟨FX.Batch3.spec93,FX.Batch3.pool93,FX.Batch3.layout93⟩) FX.Batch3.works93 _ _ _ _ (by decide +kernel)
def bags33 : List Bag := [(77194726158210796949047323339125271902179989777093709359638389338608753093290,[4,6,16,29,77,79,96,121]),(92633671389852956338856788006950326282615987732512451231566067206330503711948,[22]),(38597363079105398474523661669562635951203422344187167500973652871781632617130,[39,60,61,64,114]),(115341536360906404779899502576747487978354537254490211650198994186870666100480,[46,57,67,68,73,123]),(38597363079105398476616028914691529538921830573975763997371670529673035164330,[56,81]),(6277101735386680763835789423207666416083908700390324961280,[65,90,115]),(115790322417210952336529717160220497262186272106556906860092653394915770695680,[88]),(115792089210356248762697446947946071893095522863849111501270640965525260206080,[94])]
theorem q33 : Answered 15 111 (test ⟨FX.Batch2.spec74,FX.Batch2.pool74,FX.Batch2.layout74⟩ 15 111 bags33 115792089237316195423570985008687907853269984665640564039457584007913129639935) :=
  certify (p := ⟨FX.Batch2.spec74,FX.Batch2.pool74,FX.Batch2.layout74⟩) FX.Batch2.works74 _ _ _ _ (by decide +kernel)
def bags34 : List Bag := [(4294901760,[16,21,27,46,47,51,61,71]),(1437226410,[8,78,103]),(2863311530,[4]),(4042322160,[10]),(4278255360,[12,20,70,73,74]),(16776960,[23,57,75,87,96,98])]
theorem q34 : Answered 15 111 (test ⟨F1.Batch5.spec149,F1.Batch5.pool149,F1.Batch5.layout149⟩ 15 111 bags34 4294967295) :=
  certify (p := ⟨F1.Batch5.spec149,F1.Batch5.pool149,F1.Batch5.layout149⟩) F1.Batch5.works149 _ _ _ _ (by decide +kernel)
def bags35 : List Bag := [(15420,[16,76]),(43690,[7,28,29,34,40,59,75,77,78,92,117]),(49980,[26,51,56,71]),(61680,[18,19,43,68]),(27030,[80,83])]
theorem q35 : Answered 15 111 (test ⟨Batch4.spec80,Batch4.pool80,Batch4.layout80⟩ 15 111 bags35 65535) :=
  certify (p := ⟨Batch4.spec80,Batch4.pool80,Batch4.layout80⟩) Batch4.works80 _ _ _ _ (by decide +kernel)
def bags36 : List Bag := [(340277174703306882242637262502835978240,[23,25,49,53,61,64,73,74,78,83]),(226854911280625642308916404954512140970,[12,17]),(272225893536750770770699685945414569164,[19]),(320265757102059730318470218759311257840,[42]),(338958311018522360492699998064329424640,[50,52,54,58,97]),(120099658913272398869426332034741721690,[82,92])]
theorem q36 : Answered 15 111 (test ⟨FX.Batch2.spec58,FX.Batch2.pool58,FX.Batch2.layout58⟩ 15 111 bags36 340282366920938463463374607431768211455) :=
  certify (p := ⟨FX.Batch2.spec58,FX.Batch2.pool58,FX.Batch2.layout58⟩) FX.Batch2.works58 _ _ _ _ (by decide +kernel)
def bags37 : List Bag := [(3689517697150995660,[17]),(12297829382473034410,[8]),(17361641481138401520,[68]),(4340410370284600380,[50,51,54,55,65]),(14714161362241795020,[52,67]),(14757395258967641292,[58,66,70]),(18374966859414961920,[88,105,110,120]),(18446462603027742720,[95])]
theorem q37 : Answered 15 111 (test ⟨FX.Batch1.spec44,FX.Batch1.pool44,FX.Batch1.layout44⟩ 15 111 bags37 18446744073709551615) :=
  certify (p := ⟨FX.Batch1.spec44,FX.Batch1.pool44,FX.Batch1.layout44⟩) FX.Batch1.works44 _ _ _ _ (by decide +kernel)
def bags38 : List Bag := [(869020620,[60,61,63,83]),(4278255360,[81,86,106]),(4042322160,[59,82,84,95,99,120]),(3435973836,[36,40]),(1717986918,[65]),(252702960,[100,115])]
theorem q38 : Answered 15 111 (test ⟨FX.Batch1.spec25,FX.Batch1.pool25,FX.Batch1.layout25⟩ 15 111 bags38 4294967295) :=
  certify (p := ⟨FX.Batch1.spec25,FX.Batch1.pool25,FX.Batch1.layout25⟩) FX.Batch1.works25 _ _ _ _ (by decide +kernel)
def bags39 : List Bag := [(2863311530,[2,22,42,79,82,84]),(16776960,[13,23,63,71,78,98]),(1717986918,[17]),(3435973836,[32,92,122]),(4294901760,[46,123,124])]
theorem q39 : Answered 15 111 (test ⟨FX.Batch2.spec73,FX.Batch2.pool73,FX.Batch2.layout73⟩ 15 111 bags39 4294967295) :=
  certify (p := ⟨FX.Batch2.spec73,FX.Batch2.pool73,FX.Batch2.layout73⟩) FX.Batch2.works73 _ _ _ _ (by decide +kernel)
def bags40 : List Bag := [(43690,[76,77]),(65280,[5,80,83,85,90,106]),(61680,[20,45,46,73,95,115,123]),(13260,[55]),(23130,[96,124])]
theorem q40 : Answered 15 111 (test ⟨F1.Batch11.spec283,F1.Batch11.pool283,F1.Batch11.layout283⟩ 15 111 bags40 65535) :=
  certify (p := ⟨F1.Batch11.spec283,F1.Batch11.pool283,F1.Batch11.layout283⟩) F1.Batch11.works283 _ _ _ _ (by decide +kernel)
def bags41 : List Bag := [(340277174703306882242637262502835978240,[4,7,16,17,22,34,44,94]),(226854911280625642308916404954512140970,[13,14,38]),(338958311018522360492699998064329424640,[29,54]),(272225893536750770770699685945414569164,[55,59]),(320265757102059730318470218759311257840,[71])]
theorem q41 : Answered 15 111 (test ⟨FX.Batch0.spec23,FX.Batch0.pool23,FX.Batch0.layout23⟩ 15 111 bags41 340282366920938463463374607431768211455) :=
  certify (p := ⟨FX.Batch0.spec23,FX.Batch0.pool23,FX.Batch0.layout23⟩) FX.Batch0.works23 _ _ _ _ (by decide +kernel)
def bags42 : List Bag := [(4278255360,[51,56,63,66,71,76,97]),(4294901760,[13,28,84,103,109,118]),(1717986918,[25,26,27,49]),(3435973836,[39]),(4042322160,[52,72])]
theorem q42 : Answered 15 111 (test ⟨FX.Batch1.spec32,FX.Batch1.pool32,FX.Batch1.layout32⟩ 15 111 bags42 4294967295) :=
  certify (p := ⟨FX.Batch1.spec32,FX.Batch1.pool32,FX.Batch1.layout32⟩) FX.Batch1.works32 _ _ _ _ (by decide +kernel)
def bags43 : List Bag := [(4042322160,[13,53,58,68,103]),(3435973836,[7,32,45,77,102]),(4278255360,[50,56,70,73,74])]
theorem q43 : Answered 15 111 (test ⟨FX.Batch2.spec72,FX.Batch2.pool72,FX.Batch2.layout72⟩ 15 111 bags43 4294967295) :=
  certify (p := ⟨FX.Batch2.spec72,FX.Batch2.pool72,FX.Batch2.layout72⟩) FX.Batch2.works72 _ _ _ _ (by decide +kernel)
def bags44 : List Bag := [(226854911280625642308916404954512140970,[2]),(68059588714766641425117328443712982220,[18,23,93]),(340282366920938463444927863358058659840,[105,123]),(5192217631581239183526061278167040,[6]),(272225893536750770770699685945414569164,[50,68,69,74]),(320265757102059730318470218759311257840,[87]),(338958311018522360492699998064329424640,[85,86,89]),(340282366841710300967557013907638845440,[122])]
theorem q44 : Answered 15 111 (test ⟨F1.Batch19.spec497,F1.Batch19.pool497,F1.Batch19.layout497⟩ 15 111 bags44 340282366920938463463374607431768211455) :=
  certify (p := ⟨F1.Batch19.spec497,F1.Batch19.pool497,F1.Batch19.layout497⟩) F1.Batch19.works497 _ _ _ _ (by decide +kernel)
def bags45 : List Bag := [(226854911280625642308916404954512140970,[10,11,14]),(272225893536750770770699685945414569164,[40]),(320265757102059730318470218759311257840,[32,82]),(338958311018522360492699998064329424640,[35,38,39]),(340277174703306882242637262502835978240,[83])]
theorem q45 : Answered 15 111 (test ⟨FX.Batch4.spec121,FX.Batch4.pool121,FX.Batch4.layout121⟩ 15 111 bags45 340282366920938463463374607431768211455) :=
  certify (p := ⟨FX.Batch4.spec121,FX.Batch4.pool121,FX.Batch4.layout121⟩) FX.Batch4.works121 _ _ _ _ (by decide +kernel)
def bags46 : List Bag := [(11067990150089369190,[11]),(12297829382473034410,[4,8,89]),(3689517697150995660,[10]),(6172840429334713770,[30,46,73,105,121]),(14757395258967641292,[36]),(17361641481138401520,[50]),(18446462603027742720,[78,85,88])]
theorem q46 : Answered 15 111 (test ⟨FX.Batch3.spec87,FX.Batch3.pool87,FX.Batch3.layout87⟩ 15 111 bags46 18446744073709551615) :=
  certify (p := ⟨FX.Batch3.spec87,FX.Batch3.pool87,FX.Batch3.layout87⟩) FX.Batch3.works87 _ _ _ _ (by decide +kernel)
def bags47 : List Bag := [(4042322160,[5,29,56,59,81]),(2863311530,[10]),(252702960,[42]),(3435973836,[54,66,70,74]),(16776960,[101]),(4278255360,[114,116,119,124])]
theorem q47 : Answered 15 111 (test ⟨FX.Batch1.spec28,FX.Batch1.pool28,FX.Batch1.layout28⟩ 15 111 bags47 4294967295) :=
  certify (p := ⟨FX.Batch1.spec28,FX.Batch1.pool28,FX.Batch1.layout28⟩) FX.Batch1.works28 _ _ _ _ (by decide +kernel)
def bags48 : List Bag := [(17361641481138401520,[30,40,45,56,80,121]),(12297829382473034410,[2]),(18446462603027742720,[4,29]),(72056494543077120,[81,82,96,97]),(18374966859414961920,[98])]
theorem q48 : Answered 15 111 (test ⟨FX.Batch4.spec122,FX.Batch4.pool122,FX.Batch4.layout122⟩ 15 111 bags48 18446744073709551615) :=
  certify (p := ⟨FX.Batch4.spec122,FX.Batch4.pool122,FX.Batch4.layout122⟩) FX.Batch4.works122 _ _ _ _ (by decide +kernel)
def bags49 : List Bag := [(12297829382473034410,[17,32,42,47]),(18374966859414961920,[51,56,76]),(17361641481138401520,[55,80]),(18446462603027742720,[86])]
theorem q49 : Answered 15 111 (test ⟨FX.Batch1.spec38,FX.Batch1.pool38,FX.Batch1.layout38⟩ 15 111 bags49 18446744073709551615) :=
  certify (p := ⟨FX.Batch1.spec38,FX.Batch1.pool38,FX.Batch1.layout38⟩) FX.Batch1.works38 _ _ _ _ (by decide +kernel)
def bags50 : List Bag := [(43690,[14,53,71,89]),(4080,[80,90,95,110,115]),(61680,[100,102,103]),(65280,[121])]
theorem q50 : Answered 15 111 (test ⟨F1.Batch3.spec83,F1.Batch3.pool83,F1.Batch3.layout83⟩ 15 111 bags50 65535) :=
  certify (p := ⟨F1.Batch3.spec83,F1.Batch3.pool83,F1.Batch3.layout83⟩) F1.Batch3.works83 _ _ _ _ (by decide +kernel)
def bags51 : List Bag := [(4042322160,[56,79,84]),(2863311530,[11,35,36]),(3435973836,[45]),(16776960,[77,92]),(4294901760,[110,120])]
theorem q51 : Answered 15 111 (test ⟨F1.Batch3.spec93,F1.Batch3.pool93,F1.Batch3.layout93⟩ 15 111 bags51 4294967295) :=
  certify (p := ⟨F1.Batch3.spec93,F1.Batch3.pool93,F1.Batch3.layout93⟩) F1.Batch3.works93 _ _ _ _ (by decide +kernel)
def bags52 : List Bag := [(43690,[11,13,14,34,89]),(52428,[2,5,9,39,47,69]),(23130,[103]),(26214,[59,84])]
theorem q52 : Answered 15 111 (test ⟨FX.Batch3.spec80,FX.Batch3.pool80,FX.Batch3.layout80⟩ 15 111 bags52 65535) :=
  certify (p := ⟨FX.Batch3.spec80,FX.Batch3.pool80,FX.Batch3.layout80⟩) FX.Batch3.works80 _ _ _ _ (by decide +kernel)
def bags53 : List Bag := [(65280,[53,100,101,103,120]),(21930,[28,56,106]),(61680,[65]),(23130,[75,94]),(4080,[124])]
theorem q53 : Answered 15 111 (test ⟨FX.Batch4.spec120,FX.Batch4.pool120,FX.Batch4.layout120⟩ 15 111 bags53 65535) :=
  certify (p := ⟨FX.Batch4.spec120,FX.Batch4.pool120,FX.Batch4.layout120⟩) FX.Batch4.works120 _ _ _ _ (by decide +kernel)
def bags54 : List Bag := [(18374966859414961920,[29,49,85,89,94]),(14757395258967641292,[35,46,47]),(18446744069414584320,[100,101]),(17361641481138401520,[58])]
theorem q54 : Answered 15 111 (test ⟨FX.Batch5.spec126,FX.Batch5.pool126,FX.Batch5.layout126⟩ 15 111 bags54 18446744073709551615) :=
  certify (p := ⟨FX.Batch5.spec126,FX.Batch5.pool126,FX.Batch5.layout126⟩) FX.Batch5.works126 _ _ _ _ (by decide +kernel)
def bags55 : List Bag := [(52428,[10,35,85]),(43690,[47,86,110,124]),(13260,[43]),(15420,[38,39])]
theorem q55 : Answered 15 111 (test ⟨FX.Batch3.spec84,FX.Batch3.pool84,FX.Batch3.layout84⟩ 15 111 bags55 65535) :=
  certify (p := ⟨FX.Batch3.spec84,FX.Batch3.pool84,FX.Batch3.layout84⟩) FX.Batch3.works84 _ _ _ _ (by decide +kernel)
def bags56 : List Bag := [(12297829382473034410,[7,74,80,90,106]),(18446744069414584320,[10,36,88]),(281474976645120,[39])]
theorem q56 : Answered 15 111 (test ⟨F1.Batch2.spec72,F1.Batch2.pool72,F1.Batch2.layout72⟩ 15 111 bags56 18446744073709551615) :=
  certify (p := ⟨F1.Batch2.spec72,F1.Batch2.pool72,F1.Batch2.layout72⟩) F1.Batch2.works72 _ _ _ _ (by decide +kernel)
def bags57 : List Bag := [(4294901760,[46,56,94,95,96,121]),(3435973836,[32]),(4278255360,[50,68,74])]
theorem q57 : Answered 15 111 (test ⟨F1.Batch29.spec728,F1.Batch29.pool728,F1.Batch29.layout728⟩ 15 111 bags57 4294967295) :=
  certify (p := ⟨F1.Batch29.spec728,F1.Batch29.pool728,F1.Batch29.layout728⟩) F1.Batch29.works728 _ _ _ _ (by decide +kernel)
def bags58 : List Bag := [(2573637990,[121]),(3435973836,[57,76,109]),(2863311530,[36]),(4042322160,[58]),(4278255360,[86]),(4294901760,[105,107])]
theorem q58 : Answered 15 111 (test ⟨FX.Batch0.spec1,FX.Batch0.pool1,FX.Batch0.layout1⟩ 15 111 bags58 4294967295) :=
  certify (p := ⟨FX.Batch0.spec1,FX.Batch0.pool1,FX.Batch0.layout1⟩) FX.Batch0.works1 _ _ _ _ (by decide +kernel)
def bags59 : List Bag := [(267390960,[7,57]),(4027518960,[17,92]),(2863311530,[14]),(4042322160,[52,53,66]),(4278255360,[68])]
theorem q59 : Answered 15 111 (test ⟨FX.Batch0.spec16,FX.Batch0.pool16,FX.Batch0.layout16⟩ 15 111 bags59 4294967295) :=
  certify (p := ⟨FX.Batch0.spec16,FX.Batch0.pool16,FX.Batch0.layout16⟩) FX.Batch0.works16 _ _ _ _ (by decide +kernel)
def bags60 : List Bag := [(18446462603027742720,[2,77,88,113]),(3689348817318890700,[76,100]),(12297829382473034410,[14]),(18446744069414584320,[123]),(17361641481138401520,[19]),(18374966859414961920,[78,89])]
theorem q60 : Answered 15 111 (test ⟨FX.Batch0.spec17,FX.Batch0.pool17,FX.Batch0.layout17⟩ 15 111 bags60 18446744073709551615) :=
  certify (p := ⟨FX.Batch0.spec17,FX.Batch0.pool17,FX.Batch0.layout17⟩) FX.Batch0.works17 _ _ _ _ (by decide +kernel)
def bags61 : List Bag := [(92633671389852956338856788006950326282615987732512451231566067206330503711948,[20]),(108980789870415242751596221184647442685430573802955824978313020242741769072880,[121]),(115792089237316195417293883273301227089774477609353836086800156426807153786880,[71]),(115341536360906404779899502576747487978354537254490211650198994186870666100480,[50]),(115790322417210952336529717160220497262186272106556906860092653394915770695680,[55]),(115792089210356248762697446947946071893095522863849111501270640965525260206080,[59]),(6811299366900952677513383002322830547394270029996557842901117513206045143280,[73,98]),(452305946942230282564569207657111317430415125416237917422236927323889729280,[70])]
theorem q61 : Answered 15 111 (test ⟨FX.Batch2.spec53,FX.Batch2.pool53,FX.Batch2.layout53⟩ 15 111 bags61 115792089237316195423570985008687907853269984665640564039457584007913129639935) :=
  certify (p := ⟨FX.Batch2.spec53,FX.Batch2.pool53,FX.Batch2.layout53⟩) FX.Batch2.works53 _ _ _ _ (by decide +kernel)
def bags62 : List Bag := [(40867796201405716031848582944242791007036465176108434366867382591028163402330,[60,61,63]),(92633671389852956338856788006950326282615987732512451231566067206330503711948,[20]),(115790322417210952336529717160220497262186272106556906860092653394915770695680,[35,39,85]),(115792089237316195423570985008687907852929702298719625575994209400481361428480,[95]),(115792089237316195417293883273301227089774477609353836086800156426807153786880,[78])]
theorem q62 : Answered 15 111 (test ⟨FX.Batch1.spec29,FX.Batch1.pool29,FX.Batch1.layout29⟩ 15 111 bags62 115792089237316195423570985008687907853269984665640564039457584007913129639935) :=
  certify (p := ⟨FX.Batch1.spec29,FX.Batch1.pool29,FX.Batch1.layout29⟩) FX.Batch1.works29 _ _ _ _ (by decide +kernel)
def bags63 : List Bag := [(18446462603027742720,[68]),(14757395258967641292,[42,47]),(12297829382473034410,[38,39]),(17298062221247451120,[40]),(1148435428713435120,[45]),(12273810550958675370,[94])]
theorem q63 : Answered 15 111 (test ⟨FX.Batch0.spec15,FX.Batch0.pool15,FX.Batch0.layout15⟩ 15 111 bags63 18446744073709551615) :=
  certify (p := ⟨FX.Batch0.spec15,FX.Batch0.pool15,FX.Batch0.layout15⟩) FX.Batch0.works15 _ _ _ _ (by decide +kernel)
def bags64 : List Bag := [(115790322417210952336529717160220497262186272106556906860092653394915770695680,[78]),(77194726158210796949047323339125271902179989777093709359638389338608753093290,[13]),(115792089210356248762697446947946071893095522863849111501270640965525260206080,[27,68]),(7208846022556650298743718911046717998647158578405638228137437136679416631280,[35]),(108980789870415242751596221184647442685430573802955824978313020242741769072880,[36]),(115341536360906404779899502576747487978354537254490211650198994186870666100480,[38]),(115792089237316195417293883273301227089774477609353836086800156426807153786880,[69])]
theorem q64 : Answered 15 111 (test ⟨FX.Batch3.spec98,FX.Batch3.pool98,FX.Batch3.layout98⟩ 15 111 bags64 115792089237316195423570985008687907853269984665640564039457584007913129639935) :=
  certify (p := ⟨FX.Batch3.spec98,FX.Batch3.pool98,FX.Batch3.layout98⟩) FX.Batch3.works98 _ _ _ _ (by decide +kernel)
def bags65 : List Bag := [(4294901760,[76,101,119]),(3435973836,[50,55]),(1010580540,[51]),(4042322160,[54])]
theorem q65 : Answered 15 111 (test ⟨FX.Batch3.spec85,FX.Batch3.pool85,FX.Batch3.layout85⟩ 15 111 bags65 4294967295) :=
  certify (p := ⟨FX.Batch3.spec85,FX.Batch3.pool85,FX.Batch3.layout85⟩) FX.Batch3.works85 _ _ _ _ (by decide +kernel)
def bags66 : List Bag := [(12297829382473034410,[2,22,27,47]),(18374966859414961920,[5,66]),(17361641481138401520,[30]),(6510615555426900570,[26,28])]
theorem q66 : Answered 15 111 (test ⟨FX.Batch5.spec130,FX.Batch5.pool130,FX.Batch5.layout130⟩ 15 111 bags66 18446744073709551615) :=
  certify (p := ⟨FX.Batch5.spec130,FX.Batch5.pool130,FX.Batch5.layout130⟩) FX.Batch5.works130 _ _ _ _ (by decide +kernel)
def bags67 : List Bag := [(3435973836,[16,86]),(1010580540,[109,124]),(4278255360,[102,122]),(4294901760,[92])]
theorem q67 : Answered 15 111 (test ⟨FX.Batch0.spec4,FX.Batch0.pool4,FX.Batch0.layout4⟩ 15 111 bags67 4294967295) :=
  certify (p := ⟨FX.Batch0.spec4,FX.Batch0.pool4,FX.Batch0.layout4⟩) FX.Batch0.works4 _ _ _ _ (by decide +kernel)
def bags68 : List Bag := [(65280,[4,29,46,77]),(61680,[51,71,82]),(23130,[100])]
theorem q68 : Answered 15 111 (test ⟨FX.Batch0.spec12,FX.Batch0.pool12,FX.Batch0.layout12⟩ 15 111 bags68 65535) :=
  certify (p := ⟨FX.Batch0.spec12,FX.Batch0.pool12,FX.Batch0.layout12⟩) FX.Batch0.works12 _ _ _ _ (by decide +kernel)
def bags69 : List Bag := [(4340410370284600380,[69,83]),(12297829382473034410,[60,74]),(17361641481138401520,[22]),(18374966859414961920,[38])]
theorem q69 : Answered 15 111 (test ⟨FX.Batch2.spec64,FX.Batch2.pool64,FX.Batch2.layout64⟩ 15 111 bags69 18446744073709551615) :=
  certify (p := ⟨FX.Batch2.spec64,FX.Batch2.pool64,FX.Batch2.layout64⟩) FX.Batch2.works64 _ _ _ _ (by decide +kernel)
def bags70 : List Bag := [(4294901760,[124]),(4042322160,[46,98,121]),(2863311530,[45]),(1717986918,[35,40])]
theorem q70 : Answered 15 111 (test ⟨FX.Batch3.spec97,FX.Batch3.pool97,FX.Batch3.layout97⟩ 15 111 bags70 4294967295) :=
  certify (p := ⟨FX.Batch3.spec97,FX.Batch3.pool97,FX.Batch3.layout97⟩) FX.Batch3.works97 _ _ _ _ (by decide +kernel)
def bags71 : List Bag := [(18446744069414584320,[59,109]),(14757395258967641292,[58,73]),(12297829382473034410,[63]),(72056494543077120,[84,88]),(18374966859414961920,[86])]
theorem q71 : Answered 15 111 (test ⟨FX.Batch1.spec33,FX.Batch1.pool33,FX.Batch1.layout33⟩ 15 111 bags71 18446744073709551615) :=
  certify (p := ⟨FX.Batch1.spec33,FX.Batch1.pool33,FX.Batch1.layout33⟩) FX.Batch1.works33 _ _ _ _ (by decide +kernel)
def bags72 : List Bag := [(2863311530,[4,78]),(4294901760,[17,82,92]),(4278255360,[28]),(2774181210,[110])]
theorem q72 : Answered 15 111 (test ⟨FX.Batch1.spec27,FX.Batch1.pool27,FX.Batch1.layout27⟩ 15 111 bags72 4294967295) :=
  certify (p := ⟨FX.Batch1.spec27,FX.Batch1.pool27,FX.Batch1.layout27⟩) FX.Batch1.works27 _ _ _ _ (by decide +kernel)
def bags73 : List Bag := [(4042322160,[16,29,44]),(2863311530,[20]),(4278255360,[86]),(3435973836,[32,47])]
theorem q73 : Answered 15 111 (test ⟨FX.Batch4.spec119,FX.Batch4.pool119,FX.Batch4.layout119⟩ 15 111 bags73 4294967295) :=
  certify (p := ⟨FX.Batch4.spec119,FX.Batch4.pool119,FX.Batch4.layout119⟩) FX.Batch4.works119 _ _ _ _ (by decide +kernel)
def bags74 : List Bag := [(12297829382473034410,[63,66]),(17361641481138401520,[23]),(18374966859414961920,[38]),(18446744069414584320,[89])]
theorem q74 : Answered 15 111 (test ⟨FX.Batch4.spec113,FX.Batch4.pool113,FX.Batch4.layout113⟩ 15 111 bags74 18446744073709551615) :=
  certify (p := ⟨FX.Batch4.spec113,FX.Batch4.pool113,FX.Batch4.layout113⟩) FX.Batch4.works113 _ _ _ _ (by decide +kernel)
def bags75 : List Bag := [(1010580540,[66]),(3435973836,[70,73]),(4042322160,[74])]
theorem q75 : Answered 15 111 (test ⟨FX.Batch4.spec101,FX.Batch4.pool101,FX.Batch4.layout101⟩ 15 111 bags75 4294967295) :=
  certify (p := ⟨FX.Batch4.spec101,FX.Batch4.pool101,FX.Batch4.layout101⟩) FX.Batch4.works101 _ _ _ _ (by decide +kernel)
def bags76 : List Bag := [(4278255360,[55,105]),(1010580540,[85,110]),(3435973836,[80]),(4042322160,[90])]
theorem q76 : Answered 15 111 (test ⟨FX.Batch1.spec30,FX.Batch1.pool30,FX.Batch1.layout30⟩ 15 111 bags76 4294967295) :=
  certify (p := ⟨FX.Batch1.spec30,FX.Batch1.pool30,FX.Batch1.layout30⟩) FX.Batch1.works30 _ _ _ _ (by decide +kernel)
def bags77 : List Bag := [(4278255360,[22,47,79]),(2863311530,[50]),(3435973836,[74])]
theorem q77 : Answered 15 111 (test ⟨FX.Batch3.spec76,FX.Batch3.pool76,FX.Batch3.layout76⟩ 15 111 bags77 4294967295) :=
  certify (p := ⟨FX.Batch3.spec76,FX.Batch3.pool76,FX.Batch3.layout76⟩) FX.Batch3.works76 _ _ _ _ (by decide +kernel)
def bags78 : List Bag := [(16776960,[103]),(2863311530,[22]),(3435973836,[82])]
theorem q78 : Answered 15 111 (test ⟨FX.Batch2.spec70,FX.Batch2.pool70,FX.Batch2.layout70⟩ 15 111 bags78 4294967295) :=
  certify (p := ⟨FX.Batch2.spec70,FX.Batch2.pool70,FX.Batch2.layout70⟩) FX.Batch2.works70 _ _ _ _ (by decide +kernel)
def bags79 : List Bag := [(18446744069414584320,[56]),(12297829382473034410,[14,38,100]),(1085102596360827120,[46]),(18374966859414961920,[36])]
theorem q79 : Answered 15 111 (test ⟨FX.Batch3.spec91,FX.Batch3.pool91,FX.Batch3.layout91⟩ 15 111 bags79 18446744073709551615) :=
  certify (p := ⟨FX.Batch3.spec91,FX.Batch3.pool91,FX.Batch3.layout91⟩) FX.Batch3.works91 _ _ _ _ (by decide +kernel)
theorem q80 : Cert base (112 :: 41 :: before) (masks1[20]) := checked1 _ (List.getElem_mem (by decide))
def bags81 : List Bag := [(12297829382473034410,[4]),(18446744069414584320,[57]),(6148914692668172970,[124])]
theorem q81 : Answered 15 111 (test ⟨Batch1.spec26,Batch1.pool26,Batch1.layout26⟩ 15 111 bags81 18446744073709551615) :=
  certify (p := ⟨Batch1.spec26,Batch1.pool26,Batch1.layout26⟩) Batch1.works26 _ _ _ _ (by decide +kernel)
def bags82 : List Bag := [(4042322160,[45]),(3435973836,[7]),(4294901760,[17,92])]
theorem q82 : Answered 15 111 (test ⟨Batch1.spec34,Batch1.pool34,Batch1.layout34⟩ 15 111 bags82 4294967295) :=
  certify (p := ⟨Batch1.spec34,Batch1.pool34,Batch1.layout34⟩) Batch1.works34 _ _ _ _ (by decide +kernel)
def bags83 : List Bag := [(18446462603027742720,[14,89]),(6510615555426900570,[42])]
theorem q83 : Answered 15 111 (test ⟨F1.Batch2.spec64,F1.Batch2.pool64,F1.Batch2.layout64⟩ 15 111 bags83 18446744073709551615) :=
  certify (p := ⟨F1.Batch2.spec64,F1.Batch2.pool64,F1.Batch2.layout64⟩) F1.Batch2.works64 _ _ _ _ (by decide +kernel)
def bags84 : List Bag := [(4278255360,[80,83]),(3435973836,[66])]
theorem q84 : Answered 15 111 (test ⟨F1.Batch8.spec220,F1.Batch8.pool220,F1.Batch8.layout220⟩ 15 111 bags84 4294967295) :=
  certify (p := ⟨F1.Batch8.spec220,F1.Batch8.pool220,F1.Batch8.layout220⟩) F1.Batch8.works220 _ _ _ _ (by decide +kernel)
def bags85 : List Bag := [(2863311530,[14,110]),(4278255360,[86])]
theorem q85 : Answered 15 111 (test ⟨FX.Batch2.spec68,FX.Batch2.pool68,FX.Batch2.layout68⟩ 15 111 bags85 4294967295) :=
  certify (p := ⟨FX.Batch2.spec68,FX.Batch2.pool68,FX.Batch2.layout68⟩) FX.Batch2.works68 _ _ _ _ (by decide +kernel)
theorem q86 : Cert base (112 :: 41 :: before) (masks2[14]) := checked2 _ (List.getElem_mem (by decide))
theorem q87 : Cert base (112 :: 41 :: before) (masks2[19]) := checked2 _ (List.getElem_mem (by decide))
def bags88 : List Bag := [(17361641481138401520,[35]),(18446744069414584320,[88])]
theorem q88 : Answered 15 111 (test ⟨Batch8.spec165,Batch8.pool165,Batch8.layout165⟩ 15 111 bags88 18446744073709551615) :=
  certify (p := ⟨Batch8.spec165,Batch8.pool165,Batch8.layout165⟩) Batch8.works165 _ _ _ _ (by decide +kernel)
def bags89 : List Bag := [(4294901760,[86]),(4042322160,[98])]
theorem q89 : Answered 15 111 (test ⟨F1.Batch0.spec13,F1.Batch0.pool13,F1.Batch0.layout13⟩ 15 111 bags89 4294967295) :=
  certify (p := ⟨F1.Batch0.spec13,F1.Batch0.pool13,F1.Batch0.layout13⟩) F1.Batch0.works13 _ _ _ _ (by decide +kernel)
def bags90 : List Bag := [(15420,[86]),(61680,[64])]
theorem q90 : Answered 15 111 (test ⟨F1.Batch2.spec58,F1.Batch2.pool58,F1.Batch2.layout58⟩ 15 111 bags90 65535) :=
  certify (p := ⟨F1.Batch2.spec58,F1.Batch2.pool58,F1.Batch2.layout58⟩) F1.Batch2.works58 _ _ _ _ (by decide +kernel)
def bags91 : List Bag := [(43690,[83]),(52428,[5])]
theorem q91 : Answered 15 111 (test ⟨F1.Batch33.spec842,F1.Batch33.pool842,F1.Batch33.layout842⟩ 15 111 bags91 65535) :=
  certify (p := ⟨F1.Batch33.spec842,F1.Batch33.pool842,F1.Batch33.layout842⟩) F1.Batch33.works842 _ _ _ _ (by decide +kernel)

theorem solved : Safe (On [111,15,31,62,104]) (On [41,24,91,33,0]) :=
  finish (merge (merge (merge (merge (merge (merge q0 q1) (merge q2 (merge q3 q4))) (merge (merge q5 (merge q6 q7)) (merge q8 (merge q9 q10)))) (merge (merge (merge q11 (merge q12 q13)) (merge q14 (merge q15 q16))) (merge (merge q17 (merge q18 q19)) (merge q20 (merge q21 q22))))) (merge (merge (merge (merge q23 q24) (merge q25 (merge q26 q27))) (merge (merge q28 (merge q29 q30)) (merge q31 (merge q32 q33)))) (merge (merge (merge q34 (merge q35 q36)) (merge q37 (merge q38 q39))) (merge (merge q40 (merge q41 q42)) (merge q43 (merge q44 q45)))))) (merge (merge (merge (merge (merge q46 q47) (merge q48 (merge q49 q50))) (merge (merge q51 (merge q52 q53)) (merge q54 (merge q55 q56)))) (merge (merge (merge q57 (merge q58 q59)) (merge q60 (merge q61 q62))) (merge (merge q63 (merge q64 q65)) (merge q66 (merge q67 q68))))) (merge (merge (merge (merge q69 q70) (merge q71 (merge q72 q73))) (merge (merge q74 (merge q75 q76)) (merge q77 (merge q78 q79)))) (merge (merge (merge (rect q80 15 111) (merge q81 q82)) (merge q83 (merge q84 q85))) (merge (merge (rect q86 15 111) (merge (rect q87 15 111) q88)) (merge q89 (merge q90 q91))))))) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

end Cube5.Network.Pairs.Row15_111
#print axioms Cube5.Network.Pairs.Row15_111.solved

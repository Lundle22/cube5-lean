import Cube5.NetStampRowsExpand
import Cube5.NetworkF1Pack65

noncomputable section
namespace Cube5.Network.F1.Batch65
open Cube5.NetStamp.Rows
set_option maxHeartbeats 80000000
set_option maxRecDepth 25000

def board1625 : Board := [(plane% 39614094243639996688297361408),(plane% 1237940334433858437249794048),(plane% 35185680711682),(plane% 1237940039285381374415634432),(plane% 2097152),(plane% 512)]
theorem ready1625 : Ready board1625 :=
  NetStamp.Rows.certify (p := ⟨spec1625,pool1625,layout1625⟩) works1625 board1625 (by decide +kernel)

def board1626 : Board := [(plane% 634618355452376372654951628800),(plane% 10141205788948019846918722027546),(plane% 293367348660440694480545196400443392),(plane% 4)]
theorem ready1626 : Ready board1626 :=
  NetStamp.Rows.certify (p := ⟨spec1626,pool1626,layout1626⟩) works1626 board1626 (by decide +kernel)

def board1627 : Board := [(plane% 1330526070038235206038607852312985600),(plane% 36893488147419103232),(plane% 2251799813685248),(plane% 17210922652646071196767210632834220618),(plane% 32)]
theorem ready1627 : Ready board1627 :=
  NetStamp.Rows.certify (p := ⟨spec1627,pool1627,layout1627⟩) works1627 board1627 (by decide +kernel)

def board1628 : Board := [(plane% 2361183241434822606848),(plane% 246290604621824),(plane% 11184207433284018711854697889235566594),(plane% 86241628422584546833172057368826744)]
theorem ready1628 : Ready board1628 :=
  NetStamp.Rows.certify (p := ⟨spec1628,pool1628,layout1628⟩) works1628 board1628 (by decide +kernel)

def board1629 : Board := [(plane% 1298074214633706907132624082305024),(plane% 14341459148939842361973040269794770952),(plane% 85675433467100670193282097229070336),(plane% 4096),(plane% 1024)]
theorem ready1629 : Ready board1629 :=
  NetStamp.Rows.certify (p := ⟨spec1629,pool1629,layout1629⟩) works1629 board1629 (by decide +kernel)

def board1630 : Board := [(plane% 10384593717069655257060992658440192),(plane% 633825300114114700748351602688),(plane% 657655645870358271040159744),(plane% 116056878683004400771792896),(plane% 36893488147419103232),(plane% 590295827950892384256),(plane% 584135931886789002866176014422540296)]
theorem ready1630 : Ready board1630 :=
  NetStamp.Rows.certify (p := ⟨spec1630,pool1630,layout1630⟩) works1630 board1630 (by decide +kernel)

def board1631 : Board := [(plane% 633980080397957236239875702784),(plane% 1298074253319333134800792032641024),(plane% 18014398509481984),(plane% 20532937927075977050298625486326079488),(plane% 1298084118154021190183653731047210),(plane% 4)]
theorem ready1631 : Ready board1631 :=
  NetStamp.Rows.certify (p := ⟨spec1631,pool1631,layout1631⟩) works1631 board1631 (by decide +kernel)

def board1632 : Board := [(plane% 584135931886368564668483830443671554),(plane% 1826684514928878567556749318946816),(plane% 33947885927928715798102528851417276968),(plane% 154742504910672534362390528)]
theorem ready1632 : Ready board1632 :=
  NetStamp.Rows.certify (p := ⟨spec1632,pool1632,layout1632⟩) works1632 board1632 (by decide +kernel)

def board1633 : Board := [(plane% 10644218701201198464323575111917502472),(plane% 2949631017765893151401387798236266562),(plane% 2661461353478519974812441086768713810),(plane% 8192)]
theorem ready1633 : Ready board1633 :=
  NetStamp.Rows.certify (p := ⟨spec1633,pool1633,layout1633⟩) works1633 board1633 (by decide +kernel)

def board1634 : Board := [(plane% 792436405426485911426963603456),(plane% 14624672683126417723821856021207093256),(plane% 576460752303423488),(plane% 37154696925806592),(plane% 512)]
theorem ready1634 : Ready board1634 :=
  NetStamp.Rows.certify (p := ⟨spec1634,pool1634,layout1634⟩) works1634 board1634 (by decide +kernel)

def board1635 : Board := [(plane% 162259276829213363391578010288128),(plane% 10384593717070848530818260745060352),(plane% 29273397846343688),(plane% 40814375055953046309971753424501987330)]
theorem ready1635 : Ready board1635 :=
  NetStamp.Rows.certify (p := ⟨spec1635,pool1635,layout1635⟩) works1635 board1635 (by decide +kernel)

def board1636 : Board := [(plane% 324518553658426726783156020576256),(plane% 643917413151405530278159974400),(plane% 36182561342361440053065441349331486754),(plane% 16384),(plane% 1024)]
theorem ready1636 : Ready board1636 :=
  NetStamp.Rows.certify (p := ⟨spec1636,pool1636,layout1636⟩) works1636 board1636 (by decide +kernel)

def board1637 : Board := [(plane% 618970019642690137449562112),(plane% 154742504910672534362390528),(plane% 9304596049722579527549759553822261250),(plane% 293854085639132737722111420911224836)]
theorem ready1637 : Ready board1637 :=
  NetStamp.Rows.certify (p := ⟨spec1637,pool1637,layout1637⟩) works1637 board1637 (by decide +kernel)

def board1638 : Board := [(plane% 637681820056184228558277915485143048),(plane% 1237940076178868422318260224),(plane% 4294967296),(plane% 40564819207303376877826466643968),(plane% 659456)]
theorem ready1638 : Ready board1638 :=
  NetStamp.Rows.certify (p := ⟨spec1638,pool1638,layout1638⟩) works1638 board1638 (by decide +kernel)

def board1639 : Board := [(plane% 11023856389883628239704080285736),(plane% 1965830718365042218714081873965670410),(plane% 512),(plane% 604462927821713096839184)]
theorem ready1639 : Ready board1639 :=
  NetStamp.Rows.certify (p := ⟨spec1639,pool1639,layout1639⟩) works1639 board1639 (by decide +kernel)

def board1640 : Board := [(plane% 585350975008447987302881745612833346),(plane% 2658456427334404285751559105569357824),(plane% 549755813888),(plane% 4835703278458520993792000)]
theorem ready1640 : Ready board1640 :=
  NetStamp.Rows.certify (p := ⟨spec1640,pool1640,layout1640⟩) works1640 board1640 (by decide +kernel)

def board1641 : Board := [(plane% 309485009821345068724781056),(plane% 69206018),(plane% 5071845176803055719526068551680),(plane% 2953646180941378157158059935195486208)]
theorem ready1641 : Ready board1641 :=
  NetStamp.Rows.certify (p := ⟨spec1641,pool1641,layout1641⟩) works1641 board1641 (by decide +kernel)

def board1642 : Board := [(plane% 30191178705268593340523882480105523392),(plane% 17179869184),(plane% 335906818),(plane% 1370806935472401797272898925421924736)]
theorem ready1642 : Ready board1642 :=
  NetStamp.Rows.certify (p := ⟨spec1642,pool1642,layout1642⟩) works1642 board1642 (by decide +kernel)

def board1643 : Board := [(plane% 10709112270728081983844148679016448),(plane% 979680948685254981886400306907972322),(plane% 871666948013529672915735282370),(plane% 871512847750460670653121954498),(plane% 1237940076178869521829855232),(plane% 8192)]
theorem ready1643 : Ready board1643 :=
  NetStamp.Rows.certify (p := ⟨spec1643,pool1643,layout1643⟩) works1643 board1643 (by decide +kernel)

def board1644 : Board := [(plane% 22537570172566013259696017210104348738),(plane% 37114578520767615545645584685887684608),(plane% 5704430912826536468456911011844),(plane% 8200),(plane% 512)]
theorem ready1644 : Ready board1644 :=
  NetStamp.Rows.certify (p := ⟨spec1644,pool1644,layout1644⟩) works1644 board1644 (by decide +kernel)

def board1645 : Board := [(plane% 6659697502094020277968042542518763522),(plane% 154742504910672534362390528),(plane% 22202261367094940834095596515610864640),(plane% 2417852467891589787915232),(plane% 137438953472)]
theorem ready1645 : Ready board1645 :=
  NetStamp.Rows.certify (p := ⟨spec1645,pool1645,layout1645⟩) works1645 board1645 (by decide +kernel)

def board1646 : Board := [(plane% 2952349375615284717765391563299520514),(plane% 12682136550675316736),(plane% 36028797018963968),(plane% 563396797792256),(plane% 1237940039285416559856615424),(plane% 917504),(plane% 4096)]
theorem ready1646 : Ready board1646 :=
  NetStamp.Rows.certify (p := ⟨spec1646,pool1646,layout1646⟩) works1646 board1646 (by decide +kernel)

def board1647 : Board := [(plane% 550718771885599427076606222493843464),(plane% 79228162514264337593546047554),(plane% 1125899906842624),(plane% 562949953421312),(plane% 1416202771117174920369897707501790208),(plane% 524288)]
theorem ready1647 : Ready board1647 :=
  NetStamp.Rows.certify (p := ⟨spec1647,pool1647,layout1647⟩) works1647 board1647 (by decide +kernel)

def board1648 : Board := [(plane% 18621467138719746),(plane% 42507265664176746698742629172249467144),(plane% 672),(plane% 42506860651244704274808982174448847194)]
theorem ready1648 : Ready board1648 :=
  NetStamp.Rows.certify (p := ⟨spec1648,pool1648,layout1648⟩) works1648 board1648 (by decide +kernel)

def board1649 : Board := [(plane% 3575464294570206626951674810321178946),(plane% 36893488147419103232),(plane% 20778081610349263576301344561037312),(plane% 4870084550647397482496),(plane% 8933565530112)]
theorem ready1649 : Ready board1649 :=
  NetStamp.Rows.certify (p := ⟨spec1649,pool1649,layout1649⟩) works1649 board1649 (by decide +kernel)

end Cube5.Network.F1.Batch65

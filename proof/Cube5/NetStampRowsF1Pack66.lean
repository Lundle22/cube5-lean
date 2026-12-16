import Cube5.NetStampRowsExpand
import Cube5.NetworkF1Pack66

noncomputable section
namespace Cube5.Network.F1.Batch66
open Cube5.NetStamp.Rows
set_option maxHeartbeats 80000000
set_option maxRecDepth 25000

def board1650 : Board := [(plane% 324518553658426726783156020576256),(plane% 2202872785629011352896261317921865728),(plane% 4869944939058948997120),(plane% 2744129206648308819937888466500833682),(plane% 2744129206648308819937888466500825490)]
theorem ready1650 : Ready board1650 :=
  NetStamp.Rows.certify (p := ⟨spec1650,pool1650,layout1650⟩) works1650 board1650 (by decide +kernel)

def board1651 : Board := [(plane% 3253298510329248250284181305469960192),(plane% 162893329445160497505568368361600),(plane% 17179869184),(plane% 1298074214667501487147489260320010)]
theorem ready1651 : Ready board1651 :=
  NetStamp.Rows.certify (p := ⟨spec1651,pool1651,layout1651⟩) works1651 board1651 (by decide +kernel)

def board1652 : Board := [(plane% 618970019642690137449562112),(plane% 96473677730076196319913314237886538),(plane% 12682136550675316736),(plane% 15249055849213808594784703779592504264)]
theorem ready1652 : Ready board1652 :=
  NetStamp.Rows.certify (p := ⟨spec1652,pool1652,layout1652⟩) works1652 board1652 (by decide +kernel)

def board1653 : Board := [(plane% 10384593717069655257060992658440192),(plane% 324518553658426726783156020576256),(plane% 38685626227703353396166656),(plane% 72057594037927936),(plane% 584135947989713866011232052663713794),(plane% 16384),(plane% 8396808)]
theorem ready1653 : Ready board1653 :=
  NetStamp.Rows.certify (p := ⟨spec1653,pool1653,layout1653⟩) works1653 board1653 (by decide +kernel)

def board1654 : Board := [(plane% 584136565866675636219149613103316992),(plane% 18889465931478580854784),(plane% 36028797018963968),(plane% 43201533771089349743726146898378752),(plane% 4096),(plane% 4)]
theorem ready1654 : Ready board1654 :=
  NetStamp.Rows.certify (p := ⟨spec1654,pool1654,layout1654⟩) works1654 board1654 (by decide +kernel)

def board1655 : Board := [(plane% 35840397062637232781323410665973481536),(plane% 1370766411543902044919506972968598784),(plane% 137438953472),(plane% 4870084550651692449792)]
theorem ready1655 : Ready board1655 :=
  NetStamp.Rows.certify (p := ⟨spec1655,pool1655,layout1655⟩) works1655 board1655 (by decide +kernel)

def board1656 : Board := [(plane% 590295810358705651712),(plane% 4722366623607137767424),(plane% 1237940076179432644689264640),(plane% 27522338199191154000121414637135167938),(plane% 8)]
theorem ready1656 : Ready board1656 :=
  NetStamp.Rows.certify (p := ⟨spec1656,pool1656,layout1656⟩) works1656 board1656 (by decide +kernel)

def board1657 : Board := [(plane% 5316911983139663491615228241121378304),(plane% 166153499473114484112975882535043072),(plane% 2596148429267413814265248164610048),(plane% 649681474450409792375076102864928),(plane% 302231454903657302065160),(plane% 10546852996319242498401338061253314),(plane% 4100)]
theorem ready1657 : Ready board1657 :=
  NetStamp.Rows.certify (p := ⟨spec1657,pool1657,layout1657⟩) works1657 board1657 (by decide +kernel)

def board1658 : Board := [(plane% 595098574277142305295828663731749704),(plane% 137438953472),(plane% 80621076639029818047297323010),(plane% 4096),(plane% 1024),(plane% 604462909807315124224016)]
theorem ready1658 : Ready board1658 :=
  NetStamp.Rows.certify (p := ⟨spec1658,pool1658,layout1658⟩) works1658 board1658 (by decide +kernel)

def board1659 : Board := [(plane% 19964303461340300000319205395790843424),(plane% 158456325028528815924580450432),(plane% 2434972469529946357762),(plane% 819200)]
theorem ready1659 : Ready board1659 :=
  NetStamp.Rows.certify (p := ⟨spec1659,pool1659,layout1659⟩) works1659 board1659 (by decide +kernel)

def board1660 : Board := [(plane% 1329227995784915872903807060280344576),(plane% 198070406285660843983859875840),(plane% 948811755289642646025555311290061792),(plane% 1125899906842624),(plane% 4398046511104)]
theorem ready1660 : Ready board1660 :=
  NetStamp.Rows.certify (p := ⟨spec1660,pool1660,layout1660⟩) works1660 board1660 (by decide +kernel)

def board1661 : Board := [(plane% 594856453012876490036133989077057538),(plane% 1237940039285380274899124224),(plane% 19342813113834066795298816),(plane% 5316912166354965066446653030504857600),(plane% 4096)]
theorem ready1661 : Ready board1661 :=
  NetStamp.Rows.certify (p := ⟨spec1661,pool1661,layout1661⟩) works1661 board1661 (by decide +kernel)

def board1662 : Board := [(plane% 19342813690294819098722816),(plane% 10058527271716755433754460162),(plane% 36193514477375089645873260273233559552),(plane% 1237940039285381374415634432)]
theorem ready1662 : Ready board1662 :=
  NetStamp.Rows.certify (p := ⟨spec1662,pool1662,layout1662⟩) works1662 board1662 (by decide +kernel)

def board1663 : Board := [(plane% 3296419022087793181674229221583495176),(plane% 36028797018963968),(plane% 469762048),(plane% 1276625665513612631062778880),(plane% 2097154)]
theorem ready1663 : Ready board1663 :=
  NetStamp.Rows.certify (p := ⟨spec1663,pool1663,layout1663⟩) works1663 board1663 (by decide +kernel)

def board1664 : Board := [(plane% 1237940076178869522903597056),(plane% 6941411298021587914030067880078547424),(plane% 590295810358706470912),(plane% 17592186863616),(plane% 134217728)]
theorem ready1664 : Ready board1664 :=
  NetStamp.Rows.certify (p := ⟨spec1664,pool1664,layout1664⟩) works1664 board1664 (by decide +kernel)

def board1665 : Board := [(plane% 636682594666395426879946230749464810),(plane% 9444732965739290427392),(plane% 1239148965141024801678721024),(plane% 281474976710656),(plane% 536870912),(plane% 4194304)]
theorem ready1665 : Ready board1665 :=
  NetStamp.Rows.certify (p := ⟨spec1665,pool1665,layout1665⟩) works1665 board1665 (by decide +kernel)

def board1666 : Board := [(plane% 5316911983139663491615228241121378304),(plane% 304209524632528154466387972358930498),(plane% 151115727451828646838272),(plane% 2251799813685248),(plane% 1620037859514175217817149161352467208),(plane% 1024)]
theorem ready1666 : Ready board1666 :=
  NetStamp.Rows.certify (p := ⟨spec1666,pool1666,layout1666⟩) works1666 board1666 (by decide +kernel)

def board1667 : Board := [(plane% 4951760304715473689273597952),(plane% 1237940076178869522903597056),(plane% 118842243771396576759062200322),(plane% 5120),(plane% 4835703278458516698825344)]
theorem ready1667 : Ready board1667 :=
  NetStamp.Rows.certify (p := ⟨spec1667,pool1667,layout1667⟩) works1667 board1667 (by decide +kernel)

def board1668 : Board := [(plane% 147573952589676412928),(plane% 554623741052332329226596880642),(plane% 594860255964374943268871854354333696),(plane% 1298074253319355114618739054624768)]
theorem ready1668 : Ready board1668 :=
  NetStamp.Rows.certify (p := ⟨spec1668,pool1668,layout1668⟩) works1668 board1668 (by decide +kernel)

def board1669 : Board := [(plane% 10687582494171783600059543460700495880),(plane% 3904688387840382812188380512534823382),(plane% 1248828544699816140917298792844132820),(plane% 3904688387840380451005209446456394198)]
theorem ready1669 : Ready board1669 :=
  NetStamp.Rows.certify (p := ⟨spec1669,pool1669,layout1669⟩) works1669 board1669 (by decide +kernel)

def board1670 : Board := [(plane% 151115727451828646838272),(plane% 1237953062722725110862217216),(plane% 20769187743624320336031894887989248),(plane% 9223373446677798920),(plane% 2097154)]
theorem ready1670 : Ready board1670 :=
  NetStamp.Rows.certify (p := ⟨spec1670,pool1670,layout1670⟩) works1670 board1670 (by decide +kernel)

def board1671 : Board := [(plane% 14926558564669590254365801919957075970),(plane% 29524014769718988505096),(plane% 4096),(plane% 1276625665513049543435518976)]
theorem ready1671 : Ready board1671 :=
  NetStamp.Rows.certify (p := ⟨spec1671,pool1671,layout1671⟩) works1671 board1671 (by decide +kernel)

def board1672 : Board := [(plane% 324518553658426726783156020576256),(plane% 1370808877976562190068734650060144688),(plane% 916521525169811683189385985150419008),(plane% 2099202),(plane% 162259276834673743770176300323712)]
theorem ready1672 : Ready board1672 :=
  NetStamp.Rows.certify (p := ⟨spec1672,pool1672,layout1672⟩) works1672 board1672 (by decide +kernel)

def board1673 : Board := [(plane% 5070602400912917605986812821504),(plane% 18318788400283738230712538198323003424),(plane% 2251799813685248),(plane% 96139267525667771014260227424913482),(plane% 512),(plane% 4)]
theorem ready1673 : Ready board1673 :=
  NetStamp.Rows.certify (p := ⟨spec1673,pool1673,layout1673⟩) works1673 board1673 (by decide +kernel)

def board1674 : Board := [(plane% 18612356076115154395575829802709418690),(plane% 633982460470664602541063405568),(plane% 2305420371247858142787467546500825088),(plane% 4194304),(plane% 912)]
theorem ready1674 : Ready board1674 :=
  NetStamp.Rows.certify (p := ⟨spec1674,pool1674,layout1674⟩) works1674 board1674 (by decide +kernel)

end Cube5.Network.F1.Batch66

import Cube5.NetStampRowsExpand
import Cube5.NetworkPack4

noncomputable section
namespace Cube5.Network.Batch4
open Cube5.NetStamp.Rows
set_option maxHeartbeats 80000000
set_option maxRecDepth 25000

def board80 : Board := [(plane% 2661054754541762675618331705340854336),(plane% 13376398285514726825590850),(plane% 457246643356039400459884771877683266),(plane% 166396893371437196390437707111732120)]
theorem ready80 : Ready board80 :=
  NetStamp.Rows.certify (p := ⟨spec80,pool80,layout80⟩) works80 board80 (by decide +kernel)

def board81 : Board := [(plane% 35754683520424038602922967730089394176),(plane% 79228162514264407962290459458),(plane% 85957644368720131195897499504476168),(plane% 1208925820503207475937280)]
theorem ready81 : Ready board81 :=
  NetStamp.Rows.certify (p := ⟨spec81,pool81,layout81⟩) works81 board81 (by decide +kernel)

def board82 : Board := [(plane% 128591785428458742010963756404704064),(plane% 343178370493786558721101467205238784),(plane% 14621508993668121817500465633394720776),(plane% 38688009318740358863060994),(plane% 16384),(plane% 4096)]
theorem ready82 : Ready board82 :=
  NetStamp.Rows.certify (p := ⟨spec82,pool82,layout82⟩) works82 board82 (by decide +kernel)

def board83 : Board := [(plane% 871667441500833888193302561378),(plane% 4870697040196719869952),(plane% 10058754240460948886761799688),(plane% 15216593891019295899288617932375624704)]
theorem ready83 : Ready board83 :=
  NetStamp.Rows.certify (p := ⟨spec83,pool83,layout83⟩) works83 board83 (by decide +kernel)

def board84 : Board := [(plane% 154742504910672534362390528),(plane% 207691875618018770654269396603666432),(plane% 3408742887628116729291829848248942592),(plane% 11807608020529942298447143256213946376),(plane% 16384),(plane% 19807645091475909322876649488),(plane% 4294967300)]
theorem ready84 : Ready board84 :=
  NetStamp.Rows.certify (p := ⟨spec84,pool84,layout84⟩) works84 board84 (by decide +kernel)

def board85 : Board := [(plane% 324518553658426726783156020576256),(plane% 40564820416229160471458316550144),(plane% 13064407165743627573677494422732800),(plane% 584217061527201318137314057161900104),(plane% 5705047502183183326823479644446)]
theorem ready85 : Ready board85 :=
  NetStamp.Rows.certify (p := ⟨spec85,pool85,layout85⟩) works85 board85 (by decide +kernel)

def board86 : Board := [(plane% 595793246813328161796811064424268512),(plane% 643883563228456320661268463624),(plane% 295148477612602687496),(plane% 9015560),(plane% 2373867629785380816898)]
theorem ready86 : Ready board86 :=
  NetStamp.Rows.certify (p := ⟨spec86,pool86,layout86⟩) works86 board86 (by decide +kernel)

def board87 : Board := [(plane% 20769187434139310514121985316880384),(plane% 237840287857813862514300026888),(plane% 527342655588515655001640735342600),(plane% 584135931887350816914935115493146632),(plane% 539998884748238843457980178625303458)]
theorem ready87 : Ready board87 :=
  NetStamp.Rows.certify (p := ⟨spec87,pool87,layout87⟩) works87 board87 (by decide +kernel)

def board88 : Board := [(plane% 22569535261242873066371158885387469378),(plane% 168517005994509533291911053312),(plane% 16384),(plane% 633845247420114881809368486320),(plane% 10846218)]
theorem ready88 : Ready board88 :=
  NetStamp.Rows.certify (p := ⟨spec88,pool88,layout88⟩) works88 board88 (by decide +kernel)

def board89 : Board := [(plane% 15215295787135250034586536769230012754),(plane% 14622809434853280540318791458163261440),(plane% 5040),(plane% 592492284643073348031055277335543816)]
theorem ready89 : Ready board89 :=
  NetStamp.Rows.certify (p := ⟨spec89,pool89,layout89⟩) works89 board89 (by decide +kernel)

def board90 : Board := [(plane% 21267647932558653995283950579656687616),(plane% 1173945887693605337700973901173592456),(plane% 633980080397957236239875702784),(plane% 2373867629785311608832),(plane% 85754027804239263239247921613374050),(plane% 580679611973632),(plane% 16384)]
theorem ready90 : Ready board90 :=
  NetStamp.Rows.certify (p := ⟨spec90,pool90,layout90⟩) works90 board90 (by decide +kernel)

def board91 : Board := [(plane% 15259228784933435353218109932091506688),(plane% 79228162514840798345849471682),(plane% 281474976710656),(plane% 2364067867364899685058),(plane% 1298718098196964186499868413394952),(plane% 524288),(plane% 16384),(plane% 4)]
theorem ready91 : Ready board91 :=
  NetStamp.Rows.certify (p := ⟨spec91,pool91,layout91⟩) works91 board91 (by decide +kernel)

def board92 : Board := [(plane% 14925581838412020454162026937786073088),(plane% 1340660783393456435174876135817216),(plane% 16384),(plane% 343016111216957345934161845406274444),(plane% 720962)]
theorem ready92 : Ready board92 :=
  NetStamp.Rows.certify (p := ⟨spec92,pool92,layout92⟩) works92 board92 (by decide +kernel)

def board93 : Board := [(plane% 9610495272136685633636581054357733376),(plane% 5070602400912917605986812821504),(plane% 157349251209216578520350720),(plane% 524288),(plane% 11277019739637590686264885606615650),(plane% 10966455493682734987615027187316424712)]
theorem ready93 : Ready board93 :=
  NetStamp.Rows.certify (p := ⟨spec93,pool93,layout93⟩) works93 board93 (by decide +kernel)

def board94 : Board := [(plane% 1173783608582529765922580505777831936),(plane% 635740276391316136318247895040),(plane% 21267647932558656349552477772072355872),(plane% 738197504),(plane% 2097154),(plane% 162259276834084060431774730162820),(plane% 8)]
theorem ready94 : Ready board94 :=
  NetStamp.Rows.certify (p := ⟨spec94,pool94,layout94⟩) works94 board94 (by decide +kernel)

def board95 : Board := [(plane% 470392178829090292078892824584781824),(plane% 166234634087470273921097111080796992),(plane% 1329228669224372802015000826489077762),(plane% 2661054755766402169630401330090211328)]
theorem ready95 : Ready board95 :=
  NetStamp.Rows.certify (p := ⟨spec95,pool95,layout95⟩) works95 board95 (by decide +kernel)

def board96 : Board := [(plane% 11175161489742250420414031093159591936),(plane% 752822324169353742630191628288),(plane% 86241558304688639793060109487248194),(plane% 606345684667533096910848),(plane% 1237940039285953121565179904)]
theorem ready96 : Ready board96 :=
  NetStamp.Rows.certify (p := ⟨spec96,pool96,layout96⟩) works96 board96 (by decide +kernel)

def board97 : Board := [(plane% 14925622403231227757502873697343504384),(plane% 1300095964186153094328116579041280),(plane% 16384),(plane% 332306998946229263950317696726664010),(plane% 332306998946229263373856944423178636)]
theorem ready97 : Ready board97 :=
  NetStamp.Rows.certify (p := ⟨spec97,pool97,layout97⟩) works97 board97 (by decide +kernel)

def board98 : Board := [(plane% 158611067533439347721450291200),(plane% 552007327423589287499656519353369088),(plane% 80504790572128458433561722880),(plane% 16384),(plane% 4096),(plane% 87256193787270380299207435849040330)]
theorem ready98 : Ready board98 :=
  NetStamp.Rows.certify (p := ⟨spec98,pool98,layout98⟩) works98 board98 (by decide +kernel)

def board99 : Board := [(plane% 541339494456934272670249201292050432),(plane% 281474976710656),(plane% 4194432),(plane% 15259228874026395071753934147816361986),(plane% 16384),(plane% 79228162524064249684988789578)]
theorem ready99 : Ready board99 :=
  NetStamp.Rows.certify (p := ⟨spec99,pool99,layout99⟩) works99 board99 (by decide +kernel)

end Cube5.Network.Batch4

import Cube5.NetStampRowsExpand
import Cube5.NetworkF1Pack68

noncomputable section
namespace Cube5.Network.F1.Batch68
open Cube5.NetStamp.Rows
set_option maxHeartbeats 80000000
set_option maxRecDepth 25000

def board1700 : Board := [(plane% 9007199254741000),(plane% 595745719833877598575957453438755394),(plane% 5070602405783006664631888510976),(plane% 151115727451828781056004)]
theorem ready1700 : Ready board1700 :=
  NetStamp.Rows.certify (p := ⟨spec1700,pool1700,layout1700⟩) works1700 board1700 (by decide +kernel)

def board1701 : Board := [(plane% 10385229283222986511337484586057728),(plane% 9007199254740992),(plane% 819200),(plane% 979926872892032144669042043185765282)]
theorem ready1701 : Ready board1701 :=
  NetStamp.Rows.certify (p := ⟨spec1701,pool1701,layout1701⟩) works1701 board1701 (by decide +kernel)

def board1702 : Board := [(plane% 5070602400912917605986812821504),(plane% 20769188072452143270646739317555200),(plane% 576460752303423488),(plane% 512),(plane% 128),(plane% 39894573952791351369138208)]
theorem ready1702 : Ready board1702 :=
  NetStamp.Rows.certify (p := ⟨spec1702,pool1702,layout1702⟩) works1702 board1702 (by decide +kernel)

def board1703 : Board := [(plane% 676226390446920123911687116782305346),(plane% 3242589388155002215200606761164734464),(plane% 9903520314287554732528795660),(plane% 576460752303424160)]
theorem ready1703 : Ready board1703 :=
  NetStamp.Rows.certify (p := ⟨spec1703,pool1703,layout1703⟩) works1703 board1703 (by decide +kernel)

def board1704 : Board := [(plane% 10384593717069655257060992658440192),(plane% 1298074214633706907132624082305024),(plane% 162259276829213363391578010288128),(plane% 137438953472),(plane% 35433480192),(plane% 166163650756050847878287605174342442),(plane% 1024)]
theorem ready1704 : Ready board1704 :=
  NetStamp.Rows.certify (p := ⟨spec1704,pool1704,layout1704⟩) works1704 board1704 (by decide +kernel)

def board1705 : Board := [(plane% 20769187434139310514121985316880384),(plane% 10709112270728081983844148679016448),(plane% 643728820428397742947544596480),(plane% 1277872788811625186511848448),(plane% 158456329898473754987954438144),(plane% 2097154)]
theorem ready1705 : Ready board1705 :=
  NetStamp.Rows.certify (p := ⟨spec1705,pool1705,layout1705⟩) works1705 board1705 (by decide +kernel)

def board1706 : Board := [(plane% 157198135553822343913537602),(plane% 305009019751209557994480554249028128),(plane% 8933666193408),(plane% 1024),(plane% 36893488147419791364)]
theorem ready1706 : Ready board1706 :=
  NetStamp.Rows.certify (p := ⟨spec1706,pool1706,layout1706⟩) works1706 board1706 (by decide +kernel)

def board1707 : Board := [(plane% 305669876712751644279147525529141880),(plane% 1125899906842624),(plane% 581537278040546955269048787620180770),(plane% 4)]
theorem ready1707 : Ready board1707 :=
  NetStamp.Rows.certify (p := ⟨spec1707,pool1707,layout1707⟩) works1707 board1707 (by decide +kernel)

def board1708 : Board := [(plane% 618970019642690137449562112),(plane% 5316912225776536942032630344607170902),(plane% 5316912225776537517952950692745380182),(plane% 274877906944)]
theorem ready1708 : Ready board1708 :=
  NetStamp.Rows.certify (p := ⟨spec1708,pool1708,layout1708⟩) works1708 board1708 (by decide +kernel)

def board1709 : Board := [(plane% 19807041218861912349277683712),(plane% 13596655623940826472232822952612069450),(plane% 293367309046433814619882225297555456),(plane% 4096),(plane% 1024)]
theorem ready1709 : Ready board1709 :=
  NetStamp.Rows.certify (p := ⟨spec1709,pool1709,layout1709⟩) works1709 board1709 (by decide +kernel)

def board1710 : Board := [(plane% 5070602400912917605986812821504),(plane% 1180591620717411303424),(plane% 3917922639987215538144726812610832394),(plane% 162259276834084060466994544124836)]
theorem ready1710 : Ready board1710 :=
  NetStamp.Rows.certify (p := ⟨spec1710,pool1710,layout1710⟩) works1710 board1710 (by decide +kernel)

def board1711 : Board := [(plane% 19342813690294819098722304),(plane% 568075836228464935478849784349296),(plane% 15216044958695618020305117484218058762),(plane% 1024)]
theorem ready1711 : Ready board1711 :=
  NetStamp.Rows.certify (p := ⟨spec1711,pool1711,layout1711⟩) works1711 board1711 (by decide +kernel)

def board1712 : Board := [(plane% 24739267003013968999889233625309249536),(plane% 1329227995784915872903807060280344576),(plane% 627189298506125574144),(plane% 166153499473114484113552168361918464),(plane% 4194944)]
theorem ready1712 : Ready board1712 :=
  NetStamp.Rows.certify (p := ⟨spec1712,pool1712,layout1712⟩) works1712 board1712 (by decide +kernel)

def board1713 : Board := [(plane% 3959737611081234069233435393020166690),(plane% 19807041218861912349277683712),(plane% 549755813888),(plane% 16384)]
theorem ready1713 : Ready board1713 :=
  NetStamp.Rows.certify (p := ⟨spec1713,pool1713,layout1713⟩) works1713 board1713 (by decide +kernel)

def board1714 : Board := [(plane% 324518553658426726783156020576256),(plane% 40564819207303340847895576314400),(plane% 549755813888),(plane% 1133871366144),(plane% 926906118886884430584174133193181250)]
theorem ready1714 : Ready board1714 :=
  NetStamp.Rows.certify (p := ⟨spec1714,pool1714,layout1714⟩) works1714 board1714 (by decide +kernel)

def board1715 : Board := [(plane% 527342649699813515573275930919456),(plane% 19502243729336242569216),(plane% 34359738368),(plane% 4294967296),(plane% 4096)]
theorem ready1715 : Ready board1715 :=
  NetStamp.Rows.certify (p := ⟨spec1715,pool1715,layout1715⟩) works1715 board1715 (by decide +kernel)

def board1716 : Board := [(plane% 2741776289478498272770535113994797056),(plane% 1173783608582530061070485685129969664),(plane% 8388608),(plane% 2744128889735656401678367378714397250)]
theorem ready1716 : Ready board1716 :=
  NetStamp.Rows.certify (p := ⟨spec1716,pool1716,layout1716⟩) works1716 board1716 (by decide +kernel)

def board1717 : Board := [(plane% 11973923333611800151481499269212405760),(plane% 1110006720574146867286446702592),(plane% 576460752303423488),(plane% 1073741824),(plane% 4194304),(plane% 512),(plane% 128)]
theorem ready1717 : Ready board1717 :=
  NetStamp.Rows.certify (p := ⟨spec1717,pool1717,layout1717⟩) works1717 board1717 (by decide +kernel)

def board1718 : Board := [(plane% 1239148965105031189034008578),(plane% 576460752303423488),(plane% 15259287294895149250619519860641923400),(plane% 137573171200),(plane% 4096)]
theorem ready1718 : Ready board1718 :=
  NetStamp.Rows.certify (p := ⟨spec1718,pool1718,layout1718⟩) works1718 board1718 (by decide +kernel)

def board1719 : Board := [(plane% 14592950322150073089270745962325311490),(plane% 16384),(plane% 567907626402613717546129458991560),(plane% 567907626100382254198378521952728)]
theorem ready1719 : Ready board1719 :=
  NetStamp.Rows.certify (p := ⟨spec1719,pool1719,layout1719⟩) works1719 board1719 (by decide +kernel)

def board1720 : Board := [(plane% 11433479417998013608876458560759369984),(plane% 36028797018963968),(plane% 134217728),(plane% 2682389314130303249618953544333813762),(plane% 128)]
theorem ready1720 : Ready board1720 :=
  NetStamp.Rows.certify (p := ⟨spec1720,pool1720,layout1720⟩) works1720 board1720 (by decide +kernel)

def board1721 : Board := [(plane% 1135814952311603379116596168491520),(plane% 154742504910672534362390528),(plane% 3574899160086999610486968904808370434),(plane% 3450281501418822951996899899121598464)]
theorem ready1721 : Ready board1721 :=
  NetStamp.Rows.certify (p := ⟨spec1721,pool1721,layout1721⟩) works1721 board1721 (by decide +kernel)

def board1722 : Board := [(plane% 618970038089434211159130112),(plane% 38685626227668133590597632),(plane% 16534951277985375590316941321366700648),(plane% 15961648678222618569765419357717921800),(plane% 2097154)]
theorem ready1722 : Ready board1722 :=
  NetStamp.Rows.certify (p := ⟨spec1722,pool1722,layout1722⟩) works1722 board1722 (by decide +kernel)

def board1723 : Board := [(plane% 2952349375615287078948632998122520578),(plane% 38685626227668133590597632),(plane% 9473565010553716342784),(plane% 20769187743624342240975710291230720),(plane% 4096)]
theorem ready1723 : Ready board1723 :=
  NetStamp.Rows.certify (p := ⟨spec1723,pool1723,layout1723⟩) works1723 board1723 (by decide +kernel)

def board1724 : Board := [(plane% 27865688177108178264726165600899957322),(plane% 644504951426015615886267526144),(plane% 633983065523870800894505779216),(plane% 4)]
theorem ready1724 : Ready board1724 :=
  NetStamp.Rows.certify (p := ⟨spec1724,pool1724,layout1724⟩) works1724 board1724 (by decide +kernel)

end Cube5.Network.F1.Batch68

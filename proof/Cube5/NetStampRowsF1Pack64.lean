import Cube5.NetStampRowsExpand
import Cube5.NetworkF1Pack64

noncomputable section
namespace Cube5.Network.F1.Batch64
open Cube5.NetStamp.Rows
set_option maxHeartbeats 80000000
set_option maxRecDepth 25000

def board1600 : Board := [(plane% 1372064484481909457971387636140474368),(plane% 584135941789888878952097775716663298),(plane% 79228162514264337593543950336),(plane% 618970019642690137449562112),(plane% 1176419371093054160908109795562144),(plane% 10384593717069685233020112439389192)]
theorem ready1600 : Ready board1600 :=
  NetStamp.Rows.certify (p := ⟨spec1600,pool1600,layout1600⟩) works1600 board1600 (by decide +kernel)

def board1601 : Board := [(plane% 1329227995784915872903807060280344576),(plane% 21267647952365694653836707894244410152),(plane% 618970019642690137449562112),(plane% 37778931862957161709568),(plane% 2099202),(plane% 9007200127390520)]
theorem ready1601 : Ready board1601 :=
  NetStamp.Rows.certify (p := ⟨spec1601,pool1601,layout1601⟩) works1601 board1601 (by decide +kernel)

def board1602 : Board := [(plane% 14208720928403704643829003097982631938),(plane% 20769187434139310514121985316880384),(plane% 567907478578523485395797869068352),(plane% 1392720360021403913843146752),(plane% 137573171200),(plane% 400)]
theorem ready1602 : Ready board1602 :=
  NetStamp.Rows.certify (p := ⟨spec1602,pool1602,layout1602⟩) works1602 board1602 (by decide +kernel)

def board1603 : Board := [(plane% 19866296331954391033638588074668494986),(plane% 20769187434139310514121985316880384),(plane% 1373403728869676433097997848940905000),(plane% 9007199254740992),(plane% 16384)]
theorem ready1603 : Ready board1603 :=
  NetStamp.Rows.certify (p := ⟨spec1603,pool1603,layout1603⟩) works1603 board1603 (by decide +kernel)

def board1604 : Board := [(plane% 1267650600228229401496703205376),(plane% 154742504910672534362390528),(plane% 576460752303423488),(plane% 584135931886381637647685300863729666),(plane% 10384593717069655257060992666837000),(plane% 755578637259143771067280)]
theorem ready1604 : Ready board1604 :=
  NetStamp.Rows.certify (p := ⟨spec1604,pool1604,layout1604⟩) works1604 board1604 (by decide +kernel)

def board1605 : Board := [(plane% 5316911983139663491615228241121378304),(plane% 1330526069999549579810939684362649600),(plane% 664613997892760315648008828247081656),(plane% 3253583138744157616139219616780288866)]
theorem ready1605 : Ready board1605 :=
  NetStamp.Rows.certify (p := ⟨spec1605,pool1605,layout1605⟩) works1605 board1605 (by decide +kernel)

def board1606 : Board := [(plane% 10384593717069655257060992658440192),(plane% 13016492794210557100032),(plane% 1134945140736),(plane% 626242214380942218143019533040685514),(plane% 16384)]
theorem ready1606 : Ready board1606 :=
  NetStamp.Rows.certify (p := ⟨spec1606,pool1606,layout1606⟩) works1606 board1606 (by decide +kernel)

def board1607 : Board := [(plane% 5316911983139663491615228241121378304),(plane% 2661054675300301977263923796956413954),(plane% 527342649694943431022628533436416),(plane% 581537248155901432413806121060270088),(plane% 10384593717069667939197543333756928),(plane% 9007199254740992),(plane% 563088633888768)]
theorem ready1607 : Ready board1607 :=
  NetStamp.Rows.certify (p := ⟨spec1607,pool1607,layout1607⟩) works1607 board1607 (by decide +kernel)

def board1608 : Board := [(plane% 37154696925806592),(plane% 470480915609077032780475645475520512),(plane% 16384),(plane% 39768861540974739472669217032),(plane% 2097730)]
theorem ready1608 : Ready board1608 :=
  NetStamp.Rows.certify (p := ⟨spec1608,pool1608,layout1608⟩) works1608 board1608 (by decide +kernel)

def board1609 : Board := [(plane% 18705817340343036780293678884026589194),(plane% 1869511507583714740869755961554665504),(plane% 151115727451828646838272),(plane% 28823037615171174400),(plane% 9007199254740992),(plane% 4194304),(plane% 512)]
theorem ready1609 : Ready board1609 :=
  NetStamp.Rows.certify (p := ⟨spec1609,pool1609,layout1609⟩) works1609 board1609 (by decide +kernel)

def board1610 : Board := [(plane% 19204926885773217262949894313010528866),(plane% 638931841330010627222977150976),(plane% 9444742976380990390280),(plane% 8200),(plane% 4096)]
theorem ready1610 : Ready board1610 :=
  NetStamp.Rows.certify (p := ⟨spec1610,pool1610,layout1610⟩) works1610 board1610 (by decide +kernel)

def board1611 : Board := [(plane% 3948741762231047733232722011635956762),(plane% 12015508612790227293212495838275698688),(plane% 154742504910672534362390528),(plane% 39615327961883646384182132736)]
theorem ready1611 : Ready board1611 :=
  NetStamp.Rows.certify (p := ⟨spec1611,pool1611,layout1611⟩) works1611 board1611 (by decide +kernel)

def board1612 : Board := [(plane% 73786976294838206464),(plane% 36028797018963968),(plane% 3243891265321434393336197408052543490),(plane% 9441544),(plane% 688128)]
theorem ready1612 : Ready board1612 :=
  NetStamp.Rows.certify (p := ⟨spec1612,pool1612,layout1612⟩) works1612 board1612 (by decide +kernel)

def board1613 : Board := [(plane% 162259276829213363391578010288128),(plane% 20769188053109330157375759948185600),(plane% 157160356549901792711802880),(plane% 1298074214633706907133002039428096),(plane% 39614081257132203981147844874),(plane% 4)]
theorem ready1613 : Ready board1613 :=
  NetStamp.Rows.certify (p := ⟨spec1613,pool1613,layout1613⟩) works1613 board1613 (by decide +kernel)

def board1614 : Board := [(plane% 811656739243220795392),(plane% 36930642844344942592),(plane% 562949986975744),(plane% 1024),(plane% 22151484355426842721929674656672907948)]
theorem ready1614 : Ready board1614 :=
  NetStamp.Rows.certify (p := ⟨spec1614,pool1614,layout1614⟩) works1614 board1614 (by decide +kernel)

def board1615 : Board := [(plane% 28806904373456248155033495348475363364),(plane% 324518553658426726783156020576256),(plane% 3595747457479677237335591664573322050),(plane% 872355310607259942539781755808546848)]
theorem ready1615 : Ready board1615 :=
  NetStamp.Rows.certify (p := ⟨spec1615,pool1615,layout1615⟩) works1615 board1615 (by decide +kernel)

def board1616 : Board := [(plane% 1621294694077499927008647478798974976),(plane% 19342813113834066795298816),(plane% 4571016),(plane% 13557523172047659747551285079966402)]
theorem ready1616 : Ready board1616 :=
  NetStamp.Rows.certify (p := ⟨spec1616,pool1616,layout1616⟩) works1616 board1616 (by decide +kernel)

def board1617 : Board := [(plane% 636624272639418631266856323365470208),(plane% 633980042619025373282713993216),(plane% 590295810358706208768),(plane% 576460752303423488),(plane% 17609366470656),(plane% 567472553984),(plane% 4198400),(plane% 1024)]
theorem ready1617 : Ready board1617 :=
  NetStamp.Rows.certify (p := ⟨spec1617,pool1617,layout1617⟩) works1617 board1617 (by decide +kernel)

def board1618 : Board := [(plane% 595734935248388164494264125807755882),(plane% 9904464787579625061810470920),(plane% 12684388350489001984),(plane% 1125899906842624)]
theorem ready1618 : Ready board1618 :=
  NetStamp.Rows.certify (p := ⟨spec1618,pool1618,layout1618⟩) works1618 board1618 (by decide +kernel)

def board1619 : Board := [(plane% 633980080397957236239875702784),(plane% 316659348799488),(plane% 35871307454950569806624071923721078786),(plane% 4194304),(plane% 4)]
theorem ready1619 : Ready board1619 :=
  NetStamp.Rows.certify (p := ⟨spec1619,pool1619,layout1619⟩) works1619 board1619 (by decide +kernel)

def board1620 : Board := [(plane% 625674306754647235301634830326141194),(plane% 10384593717069655257060992658440192),(plane% 324518553658426726783156020576256),(plane% 4951760157141521099596496896),(plane% 332306998946229005119485131023028490),(plane% 134217728)]
theorem ready1620 : Ready board1620 :=
  NetStamp.Rows.certify (p := ⟨spec1620,pool1620,layout1620⟩) works1620 board1620 (by decide +kernel)

def board1621 : Board := [(plane% 35155681216300303466688535794146091754),(plane% 590295810358705651712),(plane% 1073741824),(plane% 36893488147419660288),(plane% 4096),(plane% 16)]
theorem ready1621 : Ready board1621 :=
  NetStamp.Rows.certify (p := ⟨spec1621,pool1621,layout1621⟩) works1621 board1621 (by decide +kernel)

def board1622 : Board := [(plane% 635085050452688058216003665984),(plane% 134217728),(plane% 635085340865541485501595689032),(plane% 79228162514264407962290295046)]
theorem ready1622 : Ready board1622 :=
  NetStamp.Rows.certify (p := ⟨spec1622,pool1622,layout1622⟩) works1622 board1622 (by decide +kernel)

def board1623 : Board := [(plane% 5070602400912917605986812821504),(plane% 594475168529645568),(plane% 1298074485470870585594055344783360),(plane% 3254596584940449778822153310237101058)]
theorem ready1623 : Ready board1623 :=
  NetStamp.Rows.certify (p := ⟨spec1623,pool1623,layout1623⟩) works1623 board1623 (by decide +kernel)

def board1624 : Board := [(plane% 21267647932558653966460912964485513216),(plane% 1623201885115332280135798776735545664),(plane% 1020519696564224),(plane% 1237940039285381374411440128)]
theorem ready1624 : Ready board1624 :=
  NetStamp.Rows.certify (p := ⟨spec1624,pool1624,layout1624⟩) works1624 board1624 (by decide +kernel)

end Cube5.Network.F1.Batch64

import Cube5.NetStampRowsExpand
import Cube5.NetworkPack8

noncomputable section
namespace Cube5.Network.Batch8
open Cube5.NetStamp.Rows
set_option maxHeartbeats 80000000
set_option maxRecDepth 25000

def board160 : Board := [(plane% 10384593717079129965985851726888960),(plane% 886519810633242949362135334912),(plane% 762572009853714004366346682368),(plane% 147573952589676412928),(plane% 3541775249180397768706),(plane% 24576)]
theorem ready160 : Ready board160 :=
  NetStamp.Rows.certify (p := ⟨spec160,pool160,layout160⟩) works160 board160 (by decide +kernel)

def board161 : Board := [(plane% 14708479680113485191901888420866195456),(plane% 550749818028157982069171436991119626),(plane% 16384),(plane% 576460752303559360),(plane% 135172)]
theorem ready161 : Ready board161 :=
  NetStamp.Rows.certify (p := ⟨spec161,pool161,layout161⟩) works161 board161 (by decide +kernel)

def board162 : Board := [(plane% 1329277434158324773850465431705354272),(plane% 3119047341139951655297252184736694786),(plane% 290931048044363906636802092157403136),(plane% 10384593717069655257060992666837000)]
theorem ready162 : Ready board162 :=
  NetStamp.Rows.certify (p := ⟨spec162,pool162,layout162⟩) works162 board162 (by decide +kernel)

def board163 : Board := [(plane% 77371282431295387028424706),(plane% 316659348799488),(plane% 86240815541722878675081165418004552),(plane% 1880149190673034614924860962896581410),(plane% 1024)]
theorem ready163 : Ready board163 :=
  NetStamp.Rows.certify (p := ⟨spec163,pool163,layout163⟩) works163 board163 (by decide +kernel)

def board164 : Board := [(plane% 594923648400702309988854917459345480),(plane% 1338639033841010247980518584877056),(plane% 158611067533439347721450291200),(plane% 4869944939058948997120),(plane% 688128),(plane% 20769187511511183259251131786791936)]
theorem ready164 : Ready board164 :=
  NetStamp.Rows.certify (p := ⟨spec164,pool164,layout164⟩) works164 board164 (by decide +kernel)

def board165 : Board := [(plane% 10261362652036877614258847744),(plane% 636503845912186053568279662093666370),(plane% 37778931862957161709568),(plane% 563123463389184),(plane% 8),(plane% 1237940039285381374411510020)]
theorem ready165 : Ready board165 :=
  NetStamp.Rows.certify (p := ⟨spec165,pool165,layout165⟩) works165 board165 (by decide +kernel)

def board166 : Board := [(plane% 14632228288025026948576234103271096320),(plane% 16384),(plane% 15173565800346490327915751070696870796),(plane% 128552447369147135343765248107320006)]
theorem ready166 : Ready board166 :=
  NetStamp.Rows.certify (p := ⟨spec166,pool166,layout166⟩) works166 board166 (by decide +kernel)

def board167 : Board := [(plane% 15216391781369442304115760476488466432),(plane% 2363491899985184688128),(plane% 25600),(plane% 9903520610007408130850264014)]
theorem ready167 : Ready board167 :=
  NetStamp.Rows.certify (p := ⟨spec167,pool167,layout167⟩) works167 board167 (by decide +kernel)

def board168 : Board := [(plane% 15248559999954552267535329840418816578),(plane% 1073741824),(plane% 10719253475529937795015242554540106),(plane% 16384),(plane% 2822212),(plane% 256)]
theorem ready168 : Ready board168 :=
  NetStamp.Rows.certify (p := ⟨spec168,pool168,layout168⟩) works168 board168 (by decide +kernel)

def board169 : Board := [(plane% 5316911983139663491615228241121378304),(plane% 10384593717069655257060992658440192),(plane% 324518553658426726783156020576256),(plane% 5705859711734446175563375476760),(plane% 10582280),(plane% 584135931886370926538524208442446594)]
theorem ready169 : Ready board169 :=
  NetStamp.Rows.certify (p := ⟨spec169,pool169,layout169⟩) works169 board169 (by decide +kernel)

def board170 : Board := [(plane% 5316911983139663491615228241121378304),(plane% 576460752303424000),(plane% 2741541060264288992065473501055680528),(plane% 572708555325440),(plane% 553304144045880683506902131656202498)]
theorem ready170 : Ready board170 :=
  NetStamp.Rows.certify (p := ⟨spec170,pool170,layout170⟩) works170 board170 (by decide +kernel)

def board171 : Board := [(plane% 5793752852139518443665710121984),(plane% 576460752303424000),(plane% 645160226377753328532259374080),(plane% 19204034449845323168904536324121104666)]
theorem ready171 : Ready board171 :=
  NetStamp.Rows.certify (p := ⟨spec171,pool171,layout171⟩) works171 board171 (by decide +kernel)

def board172 : Board := [(plane% 1967205496739341533926120974880637666),(plane% 21905508587530092544),(plane% 166167443629717142361215523470775170),(plane% 309485019044717105587953672)]
theorem ready172 : Ready board172 :=
  NetStamp.Rows.certify (p := ⟨spec172,pool172,layout172⟩) works172 board172 (by decide +kernel)

def board173 : Board := [(plane% 9899438479350309986829531941447925760),(plane% 1267650600228229401496703205376),(plane% 37778931862957161709568),(plane% 36028797018963968),(plane% 16384),(plane% 892426022560704125382944989713258),(plane% 147573952589677101188)]
theorem ready173 : Ready board173 :=
  NetStamp.Rows.certify (p := ⟨spec173,pool173,layout173⟩) works173 board173 (by decide +kernel)

def board174 : Board := [(plane% 20769187434139330113788113389092864),(plane% 2361257550828676605954),(plane% 633785379033701463817640329687568640),(plane% 14624106637364618030078707037944938496)]
theorem ready174 : Ready board174 :=
  NetStamp.Rows.certify (p := ⟨spec174,pool174,layout174⟩) works174 board174 (by decide +kernel)

def board175 : Board := [(plane% 771365547399234789230882956481350),(plane% 626977452848572219863450026753654784),(plane% 16384),(plane% 11408855402056456424004152866111496)]
theorem ready175 : Ready board175 :=
  NetStamp.Rows.certify (p := ⟨spec175,pool175,layout175⟩) works175 board175 (by decide +kernel)

def board176 : Board := [(plane% 550724278281129133807243991919394824),(plane% 15259227476392093111450728840904868736),(plane% 576460752304149190),(plane% 16384)]
theorem ready176 : Ready board176 :=
  NetStamp.Rows.certify (p := ⟨spec176,pool176,layout176⟩) works176 board176 (by decide +kernel)

def board177 : Board := [(plane% 14675105301927146902670550251151327496),(plane% 584135931886371223307734187178459138),(plane% 16384),(plane% 1080915422438238618390394245828)]
theorem ready177 : Ready board177 :=
  NetStamp.Rows.certify (p := ⟨spec177,pool177,layout177⟩) works177 board177 (by decide +kernel)

def board178 : Board := [(plane% 633980080397957236239875702784),(plane% 11829188058699494090093037682021642248),(plane% 571884190040068),(plane% 9903520757153518755928978218)]
theorem ready178 : Ready board178 :=
  NetStamp.Rows.certify (p := ⟨spec178,pool178,layout178⟩) works178 board178 (by decide +kernel)

def board179 : Board := [(plane% 15216391702141279789851422918375899136),(plane% 79228164878333050174755179206),(plane% 9903520609430947378546638848),(plane% 17408),(plane% 8)]
theorem ready179 : Ready board179 :=
  NetStamp.Rows.certify (p := ⟨spec179,pool179,layout179⟩) works179 board179 (by decide +kernel)

end Cube5.Network.Batch8

import Cube5.SpanFull0
import Cube5.SpanFull12
import Cube5.SpanFull15
import Cube5.SpanFull18
import Cube5.SpanFull21
import Cube5.SpanFull24
import Cube5.SpanFull27
import Cube5.SpanFull3
import Cube5.SpanFull30
import Cube5.SpanFull33
import Cube5.SpanFull36
import Cube5.SpanFull39
import Cube5.SpanFull42
import Cube5.SpanFull45
import Cube5.SpanFull48
import Cube5.SpanFull51
import Cube5.SpanFull54
import Cube5.SpanFull57
import Cube5.SpanFull6
import Cube5.SpanFull60
import Cube5.SpanFull63
import Cube5.SpanFull66
import Cube5.SpanFull69
import Cube5.SpanFull72
import Cube5.SpanFull9
noncomputable section
namespace Cube5.Network.Span
open Cube5.NetStamp.Rows
set_option maxHeartbeats 120000000
set_option maxRecDepth 45000
theorem all : Complete space :=
  finishOrder (s := [1,8,12,15,19,21,30,90,13,61,3,16,85,17,26,20,53,67,7,9,11,18,65,75,87,27,35,55,78,93,77,6,51,28,23,80,29,63,5,40,60,10,22,37,81,76,2,79,4,86,14,25,38,83,32,36,92,42,88,58,82,43,52,50,101,57,66,102,54,68,100,103,56,124,108,113,96,111,116,117,84,107,115,118,120,105,59,73,95,99,44,71,97,47,48,121,39,89,45,69,123,34,94,46,64,106,98,110,122,49,72,70,74,114,119,109]) (joinRow show1 (joinRow show8 (joinRow show12 (joinRow show15 (joinRow show19 (joinRow show21 (joinRow show30 (joinRow show90 (joinRow show13 (joinRow show61 (joinRow show3 (joinRow show16 (joinRow show85 (joinRow show17 (joinRow show26 (joinRow show20 (joinRow show53 (joinRow show67 (joinRow show7 (joinRow show9 (joinRow show11 (joinRow show18 (joinRow show65 (joinRow show75 (joinRow show87 (joinRow show27 (joinRow show35 (joinRow show55 (joinRow show78 (joinRow show93 (joinRow show77 (joinRow show6 (joinRow show51 (joinRow show28 (joinRow show23 (joinRow show80 (joinRow show29 (joinRow show63 (joinRow show5 (joinRow show40 (joinRow show60 (joinRow show10 (joinRow show22 (joinRow show37 (joinRow show81 (joinRow show76 (joinRow show2 (joinRow show79 (joinRow show4 (joinRow show86 (joinRow show14 (joinRow show25 (joinRow show38 (joinRow show83 (joinRow show32 (joinRow show36 (joinRow show92 (joinRow show42 (joinRow show88 (joinRow show58 (joinRow show82 (joinRow show43 (joinRow show52 (joinRow show50 (joinRow show101 (joinRow show57 (joinRow show66 (joinRow show102 (joinRow show54 (joinRow show68 (joinRow show100 (joinRow show103 (joinRow show56 (joinRow show124 (restEmpty [108,113,96,111,116,117,84,107,115,118,120,105,59,73,95,99,44,71,97,47,48,121,39,89,45,69,123,34,94,46,64,106,98,110,122,49,72,70,74,114,119,109] (by decide +kernel)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
end Cube5.Network.Span
#print axioms Cube5.Network.Span.all

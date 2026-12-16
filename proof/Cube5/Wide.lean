import Cube5.Wide0
import Cube5.Wide1
import Cube5.Wide2
import Cube5.Wide3
import Cube5.Wide4
import Cube5.Wide5
import Cube5.Wide6
import Cube5.Wide7
import Cube5.Wide8
import Cube5.Wide9
import Cube5.Wide10
import Cube5.Wide11
import Cube5.Wide12
import Cube5.Wide13
import Cube5.Wide14
import Cube5.Wide15
import Cube5.Wide16
import Cube5.Wide17
import Cube5.Wide18
import Cube5.Wide19
import Cube5.Wide20
import Cube5.Wide21
import Cube5.Wide22
import Cube5.Wide23
import Cube5.Wide24
import Cube5.Wide25
import Cube5.Wide26
import Cube5.Wide27
import Cube5.Wide28
import Cube5.Wide29
import Cube5.Wide30
import Cube5.Wide31
import Cube5.Wide32
import Cube5.Wide33
import Cube5.Wide34
import Cube5.Wide35
import Cube5.Wide36
import Cube5.Wide37
import Cube5.Wide38
import Cube5.Wide39
import Cube5.Wide40
import Cube5.Wide41
import Cube5.Wide42
import Cube5.Wide43
import Cube5.Wide44
import Cube5.Wide45
import Cube5.Wide46
import Cube5.Wide47
import Cube5.Wide48
import Cube5.Wide49
import Cube5.Wide50
import Cube5.Wide51
import Cube5.Wide52
import Cube5.Wide53
import Cube5.Wide54
import Cube5.Wide55
import Cube5.Wide56
import Cube5.Wide57
import Cube5.Wide58
import Cube5.Wide59
import Cube5.Wide60
import Cube5.Wide61
import Cube5.Wide62
import Cube5.Wide63
import Cube5.Wide64
import Cube5.Wide65
import Cube5.Wide66
import Cube5.Wide67
import Cube5.Wide68
import Cube5.Wide69
import Cube5.Wide70
import Cube5.Wide71
import Cube5.Wide72
import Cube5.Wide73
import Cube5.Wide74
import Cube5.Wide75
import Cube5.Wide76
import Cube5.Wide77
import Cube5.Wide78
import Cube5.Wide79
import Cube5.Wide80
import Cube5.Wide81
import Cube5.Wide82
import Cube5.Wide83
import Cube5.Wide84
import Cube5.Wide85
import Cube5.Wide86
import Cube5.Wide87
import Cube5.Wide88
import Cube5.Wide89
import Cube5.Wide90
import Cube5.Wide91
import Cube5.Wide92
import Cube5.Wide93
import Cube5.Wide94
import Cube5.Wide95
import Cube5.Wide96
import Cube5.Wide97
import Cube5.Wide98
import Cube5.Wide99
import Cube5.Wide100
import Cube5.Wide101
import Cube5.Wide102
import Cube5.Wide103
import Cube5.Wide104
import Cube5.Wide105
import Cube5.Wide106
import Cube5.Wide107
import Cube5.Wide108
import Cube5.Wide109
import Cube5.Branches
import Cube5.Templates

namespace Cube5.Wide
open Packed
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
private def catalog : Library := ⟨Pattern.get, Pattern.size, Pattern.proofs, Pattern.bounds⟩

theorem line0 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 1) :=
  one 1 37 (by decide) (line0child)

theorem line1 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 2) :=
  one 2 37 (by decide) (line1child)

theorem line2 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 3) :=
  one 3 37 (by decide) (line2child)

theorem line3 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 4) :=
  one 4 37 (by decide) (line3child)

theorem line4 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 5) :=
  one 5 37 (by decide) (line4child)

theorem line5 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 6) :=
  one 6 33 (by decide) (line5child)

theorem line6 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 7) :=
  one 7 37 (by decide) (line6child)

theorem line7 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 8) :=
  one 8 37 (by decide) (line7child)

theorem line8 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 9) :=
  one 9 33 (by decide) (line8child)

theorem line9 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 10) :=
  one 10 41 (by decide) (accepts_sound (lib := catalog) (ws := [2122107301548886233957072340135,833815126204881304959069,1027918228189553410167987,9146093741910664197232,29034942490646,9548199443478,19399336446998,25817101130774,8627001126934,2753537,13316097,13580289,1581057,922625,10622977,11019265,11441153,14982145,2112513,15165441,5786625,16273409,3565569,5273601,8835073,8311809,7788545,8056833,9110529,13067265]) (by decide +kernel))

theorem line10 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 11) :=
  one 11 37 (by decide) (line10child)

theorem line11 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 12) :=
  one 12 37 (by decide) (line11child)

theorem line12 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 13) :=
  one 13 37 (by decide) (line12child)

theorem line13 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 14) :=
  one 14 37 (by decide) (line13child)

theorem line14 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 15) :=
  one 15 41 (by decide) (line14child)

theorem line15 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 16) :=
  one 16 37 (by decide) (line15child)

theorem line16 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 17) :=
  one 17 37 (by decide) (line16child)

theorem line17 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 18) :=
  one 18 37 (by decide) (line17child)

theorem line18 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 19) :=
  one 19 37 (by decide) (line18child)

theorem line19 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 20) :=
  one 20 37 (by decide) (line19child)

theorem line20 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 21) :=
  one 21 41 (by decide) (line20child)

theorem line21 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 22) :=
  one 22 33 (by decide) (line21child)

theorem line22 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 23) :=
  one 23 37 (by decide) (line22child)

theorem line23 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 26) :=
  one 26 37 (by decide) (line23child)

theorem line24 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 27) :=
  one 27 37 (by decide) (line24child)

theorem line25 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 28) :=
  one 28 37 (by decide) (line25child)

theorem line26 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 29) :=
  one 29 37 (by decide) (line26child)

theorem line27 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 30) :=
  one 30 37 (by decide) (line27child)

theorem line28 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 31) :=
  one 31 37 (by decide) (line28child)

theorem line29 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 32) :=
  one 32 37 (by decide) (line29child)

theorem line30 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 33) :=
  one 33 37 (by decide) (line30child)

theorem line31 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 34) :=
  one 34 33 (by decide) (line31child)

theorem line32 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 35) :=
  one 35 37 (by decide) (line32child)

theorem line33 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 36) :=
  one 36 37 (by decide) (line33child)

theorem line34 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 37) :=
  one 37 33 (by decide) (line34child)

theorem line35 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 38) :=
  one 38 37 (by decide) (line35child)

theorem line36 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 39) :=
  one 39 37 (by decide) (line36child)

theorem line37 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 40) :=
  one 40 37 (by decide) (line37child)

theorem line38 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 41) :=
  one 41 37 (by decide) (line38child)

theorem line39 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 42) :=
  one 42 37 (by decide) (line39child)

theorem line40 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 43) :=
  one 43 37 (by decide) (line40child)

theorem line41 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 44) :=
  one 44 41 (by decide) (line41child)

theorem line42 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 45) :=
  one 45 37 (by decide) (line42child)

theorem line43 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 46) :=
  one 46 41 (by decide) (line43child)

theorem line44 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 47) :=
  one 47 37 (by decide) (line44child)

theorem line45 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 48) :=
  one 48 37 (by decide) (line45child)

theorem line46 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 49) :=
  one 49 37 (by decide) (line46child)

theorem line47 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 51) :=
  one 51 37 (by decide) (line47child)

theorem line48 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 52) :=
  one 52 37 (by decide) (line48child)

theorem line49 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 53) :=
  one 53 37 (by decide) (line49child)

theorem line50 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 54) :=
  one 54 33 (by decide) (line50child)

theorem line51 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 55) :=
  one 55 37 (by decide) (line51child)

theorem line52 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 57) :=
  one 57 67 (by decide) (line52child)

theorem line53 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 58) :=
  one 58 33 (by decide) (line53child)

theorem line54 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 59) :=
  one 59 33 (by decide) (line54child)

theorem line55 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 60) :=
  one 60 61 (by decide) (line55child)

theorem line56 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 61) :=
  one 61 63 (by decide) (line56child)

theorem line57 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 63) :=
  one 63 61 (by decide) (line57child)

theorem line58 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 65) :=
  one 65 33 (by decide) (line58child)

theorem line59 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 66) :=
  one 66 33 (by decide) (line59child)

theorem line60 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 67) :=
  one 67 57 (by decide) (line60child)

theorem line61 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 69) :=
  one 69 33 (by decide) (line61child)

theorem line62 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 70) :=
  one 70 33 (by decide) (line62child)

theorem line63 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 71) :=
  one 71 33 (by decide) (line63child)

theorem line64 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 73) :=
  one 73 33 (by decide) (line64child)

theorem line65 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 76) :=
  one 76 37 (by decide) (line65child)

theorem line66 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 77) :=
  one 77 37 (by decide) (line66child)

theorem line67 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 78) :=
  one 78 37 (by decide) (line67child)

theorem line68 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 79) :=
  one 79 37 (by decide) (line68child)

theorem line69 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 80) :=
  one 80 37 (by decide) (line69child)

theorem line70 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 81) :=
  one 81 33 (by decide) (line70child)

theorem line71 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 82) :=
  one 82 37 (by decide) (line71child)

theorem line72 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 84) :=
  one 84 37 (by decide) (line72child)

theorem line73 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 85) :=
  one 85 37 (by decide) (line73child)

theorem line74 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 86) :=
  one 86 37 (by decide) (line74child)

theorem line75 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 87) :=
  one 87 37 (by decide) (line75child)

theorem line76 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 88) :=
  one 88 37 (by decide) (line76child)

theorem line77 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 89) :=
  one 89 37 (by decide) (line77child)

theorem line78 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 90) :=
  one 90 37 (by decide) (line78child)

theorem line79 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 92) :=
  one 92 37 (by decide) (line79child)

theorem line80 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 93) :=
  one 93 33 (by decide) (line80child)

theorem line81 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 94) :=
  one 94 33 (by decide) (line81child)

theorem line82 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 95) :=
  one 95 37 (by decide) (line82child)

theorem line83 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 96) :=
  one 96 37 (by decide) (line83child)

theorem line84 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 97) :=
  one 97 37 (by decide) (line84child)

theorem line85 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 98) :=
  one 98 33 (by decide) (line85child)

theorem line86 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 99) :=
  one 99 37 (by decide) (line86child)

theorem line87 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 101) :=
  one 101 37 (by decide) (line87child)

theorem line88 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 102) :=
  one 102 37 (by decide) (line88child)

theorem line89 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 103) :=
  one 103 37 (by decide) (line89child)

theorem line90 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 104) :=
  one 104 37 (by decide) (line90child)

theorem line91 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 105) :=
  one 105 37 (by decide) (line91child)

theorem line92 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 106) :=
  one 106 37 (by decide) (line92child)

theorem line93 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 107) :=
  one 107 37 (by decide) (line93child)

theorem line94 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 108) :=
  one 108 37 (by decide) (line94child)

theorem line95 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 109) :=
  one 109 37 (by decide) (line95child)

theorem line96 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 110) :=
  one 110 37 (by decide) (line96child)

theorem line97 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 111) :=
  one 111 37 (by decide) (line97child)

theorem line98 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 112) :=
  one 112 37 (by decide) (line98child)

theorem line99 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 113) :=
  one 113 37 (by decide) (line99child)

theorem line100 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 114) :=
  one 114 37 (by decide) (line100child)

theorem line101 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 115) :=
  one 115 37 (by decide) (line101child)

theorem line102 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 116) :=
  one 116 37 (by decide) (line102child)

theorem line103 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 117) :=
  one 117 37 (by decide) (line103child)

theorem line104 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 118) :=
  one 118 37 (by decide) (line104child)

theorem line105 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 119) :=
  one 119 41 (by decide) (line105child)

theorem line106 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 120) :=
  one 120 37 (by decide) (line106child)

theorem line107 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 121) :=
  one 121 37 (by decide) (line107child)

theorem line108 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 122) :=
  one 122 37 (by decide) (line108child)

theorem line109 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 123) :=
  one 123 33 (by decide) (line109child)

theorem line110 : Branches [25,56,62,64,68,72,74] [24,0,50,75,83,91,100] (2 ^ 124) :=
  one 124 37 (by decide) (line110child)

theorem covered : Safe (On [25,56,62,64,68,72,74]) (On [24,0,50,75,83,91,100]) := by
  apply finish (merge (merge (merge (merge (merge (merge line0 (merge line1 line2)) (merge line3 (merge line4 line5))) (merge (merge line6 (merge line7 line8)) (merge (merge line9 line10) (merge line11 line12)))) (merge (merge (merge line13 (merge line14 line15)) (merge (merge line16 line17) (merge line18 line19))) (merge (merge line20 (merge line21 line22)) (merge (merge line23 line24) (merge line25 line26))))) (merge (merge (merge (merge line27 (merge line28 line29)) (merge (merge line30 line31) (merge line32 line33))) (merge (merge line34 (merge line35 line36)) (merge (merge line37 line38) (merge line39 line40)))) (merge (merge (merge line41 (merge line42 line43)) (merge (merge line44 line45) (merge line46 line47))) (merge (merge line48 (merge line49 line50)) (merge (merge line51 line52) (merge line53 line54)))))) (merge (merge (merge (merge (merge line55 (merge line56 line57)) (merge (merge line58 line59) (merge line60 line61))) (merge (merge line62 (merge line63 line64)) (merge (merge line65 line66) (merge line67 line68)))) (merge (merge (merge line69 (merge line70 line71)) (merge (merge line72 line73) (merge line74 line75))) (merge (merge line76 (merge line77 line78)) (merge (merge line79 line80) (merge line81 line82))))) (merge (merge (merge (merge line83 (merge line84 line85)) (merge (merge line86 line87) (merge line88 line89))) (merge (merge line90 (merge line91 line92)) (merge (merge line93 line94) (merge line95 line96)))) (merge (merge (merge line97 (merge line98 line99)) (merge (merge line100 line101) (merge line102 line103))) (merge (merge line104 (merge line105 line106)) (merge (merge line107 line108) (merge line109 line110)))))))
  · decide +kernel
  · unfold Bit; decide +kernel

theorem defend : Delay.Answer (On [25,56,62,64,68,72,74]) (On [0,50,75,83,91,100]) :=
  intervention 24 (by decide) covered

end Cube5.Wide

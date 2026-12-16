import Cube5.SPushMFCore
import Cube5.SPushMFDirect00
import Cube5.SPushMFDirect01
import Cube5.SPushMFDirect02
import Cube5.SPushMFDirect03
import Cube5.SPushMFDirect04
import Cube5.SPushMFDirect05
import Cube5.SPushMFDirect06
import Cube5.SPushMFDirect07
import Cube5.SPushMFDirect08
import Cube5.SPushMFDirect09
import Cube5.SPushMFDirect10
import Cube5.SPushMFDirect11
import Cube5.SPushMFDirect12
import Cube5.SPushMFDirect13
import Cube5.SPushMFDirect14
import Cube5.SPushMFDirect15
import Cube5.SPushMFDirect16
import Cube5.SPushMFDirect17
import Cube5.SPushMFDirect18
import Cube5.SPushMFDirect19
import Cube5.SPushMFDirect20
import Cube5.SPushMFDirect21
import Cube5.SPushMFDirect22
import Cube5.SPushMFDirect23
import Cube5.SPushMFDirect24
import Cube5.SPushMFDirect25
import Cube5.SPushMFDirect26
import Cube5.SPushMFDirect27
import Cube5.SPushMFDirect28
import Cube5.SPushMFDirect29
import Cube5.SPushMFDirect30
import Cube5.SPushMFDirect31
import Cube5.SPushMFDirect32
import Cube5.SPushMFDirect33
import Cube5.SPushMFDirect34
import Cube5.SPushMFDirect35
import Cube5.SPushMFDirect36
import Cube5.SPushMFDirect37
import Cube5.SPushMFDirect38
import Cube5.SPushMFDirect39
import Cube5.SPushMFDirect40

noncomputable section
namespace Cube5.MainForcedOff
open NetStamp NetStamp.Rows Delay 
set_option maxRecDepth 30000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 50000

theorem case0 (x : Cell) (free : Free (On [62,1,6,11,16]) (On [21,0,24,33,91,104]) x) :
    Safe (On (x :: [62,1,6,11,16])) (On [21,0,24,33,91,104]) :=
  allPairs direct0 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case1 (x : Cell) (free : Free (On [62,1,6,11,21]) (On [16,0,24,33,91,104]) x) :
    Safe (On (x :: [62,1,6,11,21])) (On [16,0,24,33,91,104]) :=
  allPairs direct1 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case2 (x : Cell) (free : Free (On [62,1,6,16,21]) (On [11,0,24,33,91,104]) x) :
    Safe (On (x :: [62,1,6,16,21])) (On [11,0,24,33,91,104]) :=
  allPairs direct2 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case3 (x : Cell) (free : Free (On [62,1,11,16,21]) (On [6,0,24,33,91,104]) x) :
    Safe (On (x :: [62,1,11,16,21])) (On [6,0,24,33,91,104]) :=
  allPairs direct3 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case4 (x : Cell) (free : Free (On [62,2,7,12,17]) (On [22,0,24,33,91,104]) x) :
    Safe (On (x :: [62,2,7,12,17])) (On [22,0,24,33,91,104]) :=
  allPairs direct4 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case5 (x : Cell) (free : Free (On [62,2,7,12,22]) (On [17,0,24,33,91,104]) x) :
    Safe (On (x :: [62,2,7,12,22])) (On [17,0,24,33,91,104]) :=
  allPairs direct5 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case6 (x : Cell) (free : Free (On [62,2,7,17,22]) (On [12,0,24,33,91,104]) x) :
    Safe (On (x :: [62,2,7,17,22])) (On [12,0,24,33,91,104]) :=
  allPairs direct6 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case7 (x : Cell) (free : Free (On [62,4,8,12,16]) (On [20,0,24,33,91,104]) x) :
    Safe (On (x :: [62,4,8,12,16])) (On [20,0,24,33,91,104]) :=
  allPairs direct7 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case8 (x : Cell) (free : Free (On [62,4,8,12,20]) (On [16,0,24,33,91,104]) x) :
    Safe (On (x :: [62,4,8,12,20])) (On [16,0,24,33,91,104]) :=
  allPairs direct8 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case9 (x : Cell) (free : Free (On [62,4,8,16,20]) (On [12,0,24,33,91,104]) x) :
    Safe (On (x :: [62,4,8,16,20])) (On [12,0,24,33,91,104]) :=
  allPairs direct9 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case10 (x : Cell) (free : Free (On [62,5,6,7,8]) (On [9,0,24,33,91,104]) x) :
    Safe (On (x :: [62,5,6,7,8])) (On [9,0,24,33,91,104]) :=
  allPairs direct10 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case11 (x : Cell) (free : Free (On [62,5,30,55,80]) (On [105,0,24,33,91,104]) x) :
    Safe (On (x :: [62,5,30,55,80])) (On [105,0,24,33,91,104]) :=
  allPairs direct11 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case12 (x : Cell) (free : Free (On [62,5,30,55,105]) (On [80,0,24,33,91,104]) x) :
    Safe (On (x :: [62,5,30,55,105])) (On [80,0,24,33,91,104]) :=
  allPairs direct12 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case13 (x : Cell) (free : Free (On [62,5,30,80,105]) (On [55,0,24,33,91,104]) x) :
    Safe (On (x :: [62,5,30,80,105])) (On [55,0,24,33,91,104]) :=
  allPairs direct13 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case14 (x : Cell) (free : Free (On [62,5,31,57,83]) (On [109,0,24,33,91,104]) x) :
    Safe (On (x :: [62,5,31,57,83])) (On [109,0,24,33,91,104]) :=
  allPairs direct14 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case15 (x : Cell) (free : Free (On [62,5,31,57,109]) (On [83,0,24,33,91,104]) x) :
    Safe (On (x :: [62,5,31,57,109])) (On [83,0,24,33,91,104]) :=
  allPairs direct15 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case16 (x : Cell) (free : Free (On [62,5,31,83,109]) (On [57,0,24,33,91,104]) x) :
    Safe (On (x :: [62,5,31,83,109])) (On [57,0,24,33,91,104]) :=
  allPairs direct16 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case17 (x : Cell) (free : Free (On [62,5,55,80,105]) (On [30,0,24,33,91,104]) x) :
    Safe (On (x :: [62,5,55,80,105])) (On [30,0,24,33,91,104]) :=
  allPairs direct17 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case18 (x : Cell) (free : Free (On [62,6,31,56,81]) (On [106,0,24,33,91,104]) x) :
    Safe (On (x :: [62,6,31,56,81])) (On [106,0,24,33,91,104]) :=
  allPairs direct18 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case19 (x : Cell) (free : Free (On [62,6,31,56,106]) (On [81,0,24,33,91,104]) x) :
    Safe (On (x :: [62,6,31,56,106])) (On [81,0,24,33,91,104]) :=
  allPairs direct19 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case20 (x : Cell) (free : Free (On [62,6,31,81,106]) (On [56,0,24,33,91,104]) x) :
    Safe (On (x :: [62,6,31,81,106])) (On [56,0,24,33,91,104]) :=
  allPairs direct20 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case21 (x : Cell) (free : Free (On [62,7,12,17,22]) (On [2,0,24,33,91,104]) x) :
    Safe (On (x :: [62,7,12,17,22])) (On [2,0,24,33,91,104]) :=
  allPairs direct21 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case22 (x : Cell) (free : Free (On [62,7,32,57,82]) (On [107,0,24,33,91,104]) x) :
    Safe (On (x :: [62,7,32,57,82])) (On [107,0,24,33,91,104]) :=
  allPairs direct22 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case23 (x : Cell) (free : Free (On [62,7,32,57,107]) (On [82,0,24,33,91,104]) x) :
    Safe (On (x :: [62,7,32,57,107])) (On [82,0,24,33,91,104]) :=
  allPairs direct23 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case24 (x : Cell) (free : Free (On [62,7,32,82,107]) (On [57,0,24,33,91,104]) x) :
    Safe (On (x :: [62,7,32,82,107])) (On [57,0,24,33,91,104]) :=
  allPairs direct24 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case25 (x : Cell) (free : Free (On [62,7,57,82,107]) (On [32,0,24,33,91,104]) x) :
    Safe (On (x :: [62,7,57,82,107])) (On [32,0,24,33,91,104]) :=
  allPairs direct25 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case26 (x : Cell) (free : Free (On [62,8,12,16,20]) (On [4,0,24,33,91,104]) x) :
    Safe (On (x :: [62,8,12,16,20])) (On [4,0,24,33,91,104]) :=
  allPairs direct26 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case27 (x : Cell) (free : Free (On [62,10,35,60,85]) (On [110,0,24,33,91,104]) x) :
    Safe (On (x :: [62,10,35,60,85])) (On [110,0,24,33,91,104]) :=
  allPairs direct27 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case28 (x : Cell) (free : Free (On [62,10,35,60,110]) (On [85,0,24,33,91,104]) x) :
    Safe (On (x :: [62,10,35,60,110])) (On [85,0,24,33,91,104]) :=
  allPairs direct28 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case29 (x : Cell) (free : Free (On [62,10,35,85,110]) (On [60,0,24,33,91,104]) x) :
    Safe (On (x :: [62,10,35,85,110])) (On [60,0,24,33,91,104]) :=
  allPairs direct29 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case30 (x : Cell) (free : Free (On [62,20,40,60,80]) (On [100,0,24,33,91,104]) x) :
    Safe (On (x :: [62,20,40,60,80])) (On [100,0,24,33,91,104]) :=
  allPairs direct30 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case31 (x : Cell) (free : Free (On [62,20,40,60,100]) (On [80,0,24,33,91,104]) x) :
    Safe (On (x :: [62,20,40,60,100])) (On [80,0,24,33,91,104]) :=
  allPairs direct31 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case32 (x : Cell) (free : Free (On [62,20,40,80,100]) (On [60,0,24,33,91,104]) x) :
    Safe (On (x :: [62,20,40,80,100])) (On [60,0,24,33,91,104]) :=
  allPairs direct32 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case33 (x : Cell) (free : Free (On [62,20,45,70,95]) (On [120,0,24,33,91,104]) x) :
    Safe (On (x :: [62,20,45,70,95])) (On [120,0,24,33,91,104]) :=
  allPairs direct33 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case34 (x : Cell) (free : Free (On [62,20,45,70,120]) (On [95,0,24,33,91,104]) x) :
    Safe (On (x :: [62,20,45,70,120])) (On [95,0,24,33,91,104]) :=
  allPairs direct34 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case35 (x : Cell) (free : Free (On [62,20,45,95,120]) (On [70,0,24,33,91,104]) x) :
    Safe (On (x :: [62,20,45,95,120])) (On [70,0,24,33,91,104]) :=
  allPairs direct35 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case36 (x : Cell) (free : Free (On [62,30,35,40,45]) (On [25,0,24,33,91,104]) x) :
    Safe (On (x :: [62,30,35,40,45])) (On [25,0,24,33,91,104]) :=
  allPairs direct36 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case37 (x : Cell) (free : Free (On [62,31,36,41,46]) (On [26,0,24,33,91,104]) x) :
    Safe (On (x :: [62,31,36,41,46])) (On [26,0,24,33,91,104]) :=
  allPairs direct37 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case38 (x : Cell) (free : Free (On [62,32,37,42,47]) (On [27,0,24,33,91,104]) x) :
    Safe (On (x :: [62,32,37,42,47])) (On [27,0,24,33,91,104]) :=
  allPairs direct38 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case39 (x : Cell) (free : Free (On [62,35,60,85,110]) (On [10,0,24,33,91,104]) x) :
    Safe (On (x :: [62,35,60,85,110])) (On [10,0,24,33,91,104]) :=
  allPairs direct39 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

theorem case40 (x : Cell) (free : Free (On [62,45,70,95,120]) (On [20,0,24,33,91,104]) x) :
    Safe (On (x :: [62,45,70,95,120])) (On [20,0,24,33,91,104]) :=
  allPairs direct40 (by unfold Double.enough; decide +kernel) (by decide +kernel) x free

end Cube5.MainForcedOff
#print axioms Cube5.MainForcedOff.case0
#print axioms Cube5.MainForcedOff.case40

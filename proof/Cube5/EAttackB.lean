import Cube5.EAttackBCore
import Cube5.EAttackBA0
import Cube5.EAttackBA1
import Cube5.EAttackBA2
import Cube5.EAttackBA3
import Cube5.EAttackBA4
import Cube5.EAttackBA5
import Cube5.EAttackBA6
import Cube5.EAttackBA7
import Cube5.EAttackBA8
import Cube5.EAttackBA9
import Cube5.EAttackBA10
import Cube5.EAttackBA11
import Cube5.EAttackBA12
import Cube5.EAttackBA13
import Cube5.EAttackBA14
import Cube5.EAttackBA15
import Cube5.EAttackBA16
import Cube5.EAttackBA17
import Cube5.EAttackBA18
import Cube5.EAttackBA19
import Cube5.EAttackBA20
import Cube5.EAttackBA21
import Cube5.EAttackBA22
import Cube5.EAttackBA23
import Cube5.EAttackBA24
import Cube5.EAttackBA25
import Cube5.EAttackBA26
import Cube5.EAttackBA27
import Cube5.EAttackBA28
import Cube5.EAttackBA29
import Cube5.EAttackBA30
import Cube5.EAttackBA31
import Cube5.EAttackBA32
import Cube5.EAttackBA33
import Cube5.EAttackBA34
import Cube5.EAttackBA35
import Cube5.EAttackBA36
import Cube5.EAttackBA37
import Cube5.EAttackBA38
import Cube5.EAttackBA39
import Cube5.EAttackBA40
import Cube5.EAttackBA41
import Cube5.EAttackBA42
import Cube5.EAttackBA43
import Cube5.EAttackBB0
import Cube5.EAttackBB1
import Cube5.EAttackBB2
import Cube5.EAttackBB3
import Cube5.EAttackBB4
import Cube5.EAttackBB5
import Cube5.EAttackBB6
import Cube5.EAttackBB7
import Cube5.EAttackBB8
import Cube5.EAttackBB9
import Cube5.EAttackBB10
import Cube5.EAttackBB11
import Cube5.EAttackBB12
import Cube5.EAttackBB13
import Cube5.EAttackBB14
import Cube5.EAttackBB15
import Cube5.EAttackBB16
import Cube5.EAttackBB17
import Cube5.EAttackBB18
import Cube5.EAttackBB19
import Cube5.EAttackBB20
import Cube5.EAttackBB21
import Cube5.EAttackBB22
import Cube5.EAttackBB23
import Cube5.EAttackBB24
import Cube5.EAttackBB25
import Cube5.EAttackBB26
import Cube5.EAttackBB27
import Cube5.EAttackBB28
import Cube5.EAttackBB29
import Cube5.EAttackBB30
import Cube5.EAttackBB31

namespace Cube5.EAttack.B
open Packed
set_option maxRecDepth 10000
set_option maxHeartbeats 48000000

private def table : Nat :=
  ((((((cellsA0 ||| cellsA1) ||| (cellsA2 ||| cellsA3)) ||| ((cellsA4 ||| cellsA5) ||| (cellsA6 ||| (cellsA7 ||| cellsA8)))) ||| (((cellsA9 ||| cellsA10) ||| (cellsA11 ||| (cellsA12 ||| cellsA13))) ||| ((cellsA14 ||| cellsA15) ||| (cellsA16 ||| (cellsA17 ||| cellsA18))))) ||| ((((cellsA19 ||| cellsA20) ||| (cellsA21 ||| cellsA22)) ||| ((cellsA23 ||| cellsA24) ||| (cellsA25 ||| (cellsA26 ||| cellsA27)))) ||| (((cellsA28 ||| cellsA29) ||| (cellsA30 ||| (cellsA31 ||| cellsA32))) ||| ((cellsA33 ||| cellsA34) ||| (cellsA35 ||| (cellsA36 ||| cellsA37)))))) ||| (((((cellsA38 ||| cellsA39) ||| (cellsA40 ||| cellsA41)) ||| ((cellsA42 ||| cellsA43) ||| (cellsB0 ||| (cellsB1 ||| cellsB2)))) ||| (((cellsB3 ||| cellsB4) ||| (cellsB5 ||| (cellsB6 ||| cellsB7))) ||| ((cellsB8 ||| cellsB9) ||| (cellsB10 ||| (cellsB11 ||| cellsB12))))) ||| ((((cellsB13 ||| cellsB14) ||| (cellsB15 ||| cellsB16)) ||| ((cellsB17 ||| cellsB18) ||| (cellsB19 ||| (cellsB20 ||| cellsB21)))) ||| (((cellsB22 ||| cellsB23) ||| (cellsB24 ||| (cellsB25 ||| cellsB26))) ||| ((cellsB27 ||| cellsB28) ||| (cellsB29 ||| (cellsB30 ||| cellsB31)))))))

private theorem coverage : TriGrid.Book [41,31,62,104] [112,83,24,91,33,0] table :=
  (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join safeA0 safeA1) (TriGrid.join safeA2 safeA3)) (TriGrid.join (TriGrid.join safeA4 safeA5) (TriGrid.join safeA6 (TriGrid.join safeA7 safeA8)))) (TriGrid.join (TriGrid.join (TriGrid.join safeA9 safeA10) (TriGrid.join safeA11 (TriGrid.join safeA12 safeA13))) (TriGrid.join (TriGrid.join safeA14 safeA15) (TriGrid.join safeA16 (TriGrid.join safeA17 safeA18))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join safeA19 safeA20) (TriGrid.join safeA21 safeA22)) (TriGrid.join (TriGrid.join safeA23 safeA24) (TriGrid.join safeA25 (TriGrid.join safeA26 safeA27)))) (TriGrid.join (TriGrid.join (TriGrid.join safeA28 safeA29) (TriGrid.join safeA30 (TriGrid.join safeA31 safeA32))) (TriGrid.join (TriGrid.join safeA33 safeA34) (TriGrid.join safeA35 (TriGrid.join safeA36 safeA37)))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join safeA38 safeA39) (TriGrid.join safeA40 safeA41)) (TriGrid.join (TriGrid.join safeA42 safeA43) (TriGrid.join safeB0 (TriGrid.join safeB1 safeB2)))) (TriGrid.join (TriGrid.join (TriGrid.join safeB3 safeB4) (TriGrid.join safeB5 (TriGrid.join safeB6 safeB7))) (TriGrid.join (TriGrid.join safeB8 safeB9) (TriGrid.join safeB10 (TriGrid.join safeB11 safeB12))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join safeB13 safeB14) (TriGrid.join safeB15 safeB16)) (TriGrid.join (TriGrid.join safeB17 safeB18) (TriGrid.join safeB19 (TriGrid.join safeB20 safeB21)))) (TriGrid.join (TriGrid.join (TriGrid.join safeB22 safeB23) (TriGrid.join safeB24 (TriGrid.join safeB25 safeB26))) (TriGrid.join (TriGrid.join safeB27 safeB28) (TriGrid.join safeB29 (TriGrid.join safeB30 safeB31)))))))

theorem ordinary : Ordinary := by
  unfold Ordinary
  exact (TriGrid.union (TriGrid.group 112 calmPool pool pool coverage (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (TriGrid.group 112 pool calmPool pool coverage (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

theorem reduce : Rest → EAttack.Rest := bridge ordinary

end Cube5.EAttack.B

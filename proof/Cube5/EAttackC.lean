import Cube5.EAttackCCore
import Cube5.EAttackCS0
import Cube5.EAttackCS1
import Cube5.EAttackCS2
import Cube5.EAttackCS3
import Cube5.EAttackCS4
import Cube5.EAttackCS5
import Cube5.EAttackCS6
import Cube5.EAttackCS7
import Cube5.EAttackCS8
import Cube5.EAttackCS9
import Cube5.EAttackCS10
import Cube5.EAttackCS11
import Cube5.EAttackCS12
import Cube5.EAttackCS13
import Cube5.EAttackCS14
import Cube5.EAttackCS15
import Cube5.EAttackCS16
import Cube5.EAttackCS17
import Cube5.EAttackCS18
import Cube5.EAttackCS19
import Cube5.EAttackCS20
import Cube5.EAttackCS21
import Cube5.EAttackCS22
import Cube5.EAttackCS23
import Cube5.EAttackCS24
import Cube5.EAttackCS25
import Cube5.EAttackCS26
import Cube5.EAttackCS27
import Cube5.EAttackCS28
import Cube5.EAttackCS29
import Cube5.EAttackCS30
import Cube5.EAttackCS31
import Cube5.EAttackCS32
import Cube5.EAttackCS33
import Cube5.EAttackCS34
import Cube5.EAttackCS35
import Cube5.EAttackCS36
import Cube5.EAttackCS37
import Cube5.EAttackCS38
import Cube5.EAttackCS39
import Cube5.EAttackCS40
import Cube5.EAttackCS41
import Cube5.EAttackCS42
import Cube5.EAttackCS43
import Cube5.EAttackCS44
import Cube5.EAttackCS45
import Cube5.EAttackCS46
import Cube5.EAttackCS47
import Cube5.EAttackCS48
import Cube5.EAttackCS49
import Cube5.EAttackCS50

namespace Cube5.EAttack.C
open Packed
set_option maxRecDepth 10000
set_option maxHeartbeats 48000000

private def table : Nat :=
  (((((cellsS0 ||| (cellsS1 ||| cellsS2)) ||| (cellsS3 ||| (cellsS4 ||| cellsS5))) ||| ((cellsS6 ||| (cellsS7 ||| cellsS8)) ||| (cellsS9 ||| (cellsS10 ||| cellsS11)))) ||| (((cellsS12 ||| (cellsS13 ||| cellsS14)) ||| (cellsS15 ||| (cellsS16 ||| cellsS17))) ||| ((cellsS18 ||| (cellsS19 ||| cellsS20)) ||| ((cellsS21 ||| cellsS22) ||| (cellsS23 ||| cellsS24))))) ||| ((((cellsS25 ||| (cellsS26 ||| cellsS27)) ||| (cellsS28 ||| (cellsS29 ||| cellsS30))) ||| ((cellsS31 ||| (cellsS32 ||| cellsS33)) ||| ((cellsS34 ||| cellsS35) ||| (cellsS36 ||| cellsS37)))) ||| (((cellsS38 ||| (cellsS39 ||| cellsS40)) ||| (cellsS41 ||| (cellsS42 ||| cellsS43))) ||| ((cellsS44 ||| (cellsS45 ||| cellsS46)) ||| ((cellsS47 ||| cellsS48) ||| (cellsS49 ||| cellsS50))))))

private theorem coverage : TriGrid.Book [112,31,62,104] [124,41,24,91,33,0] table :=
  (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join safeS0 (TriGrid.join safeS1 safeS2)) (TriGrid.join safeS3 (TriGrid.join safeS4 safeS5))) (TriGrid.join (TriGrid.join safeS6 (TriGrid.join safeS7 safeS8)) (TriGrid.join safeS9 (TriGrid.join safeS10 safeS11)))) (TriGrid.join (TriGrid.join (TriGrid.join safeS12 (TriGrid.join safeS13 safeS14)) (TriGrid.join safeS15 (TriGrid.join safeS16 safeS17))) (TriGrid.join (TriGrid.join safeS18 (TriGrid.join safeS19 safeS20)) (TriGrid.join (TriGrid.join safeS21 safeS22) (TriGrid.join safeS23 safeS24))))) (TriGrid.join (TriGrid.join (TriGrid.join (TriGrid.join safeS25 (TriGrid.join safeS26 safeS27)) (TriGrid.join safeS28 (TriGrid.join safeS29 safeS30))) (TriGrid.join (TriGrid.join safeS31 (TriGrid.join safeS32 safeS33)) (TriGrid.join (TriGrid.join safeS34 safeS35) (TriGrid.join safeS36 safeS37)))) (TriGrid.join (TriGrid.join (TriGrid.join safeS38 (TriGrid.join safeS39 safeS40)) (TriGrid.join safeS41 (TriGrid.join safeS42 safeS43))) (TriGrid.join (TriGrid.join safeS44 (TriGrid.join safeS45 safeS46)) (TriGrid.join (TriGrid.join safeS47 safeS48) (TriGrid.join safeS49 safeS50))))))

theorem ordinary : Ordinary := by
  unfold Ordinary
  exact (TriGrid.union (TriGrid.union (TriGrid.group 124 calmPool pool pool coverage (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (TriGrid.group 124 danger1 side1 pool coverage (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (TriGrid.group 124 danger2 side2 pool coverage (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

theorem reduce : Rest → EAttack.B.Rest := bridge ordinary

end Cube5.EAttack.C

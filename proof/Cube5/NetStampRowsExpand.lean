import Cube5.NetStampRows

namespace Cube5.NetStamp.Rows
open Lean Lean.Elab Lean.Elab.Term
/-- Expand a 125-bit column into the two cell-pair masks.
    The kernel checks the identities in the proof of fits. -/
elab "plane% " s:num : term => do
  let n := s.getNat
  let mut a := 0
  let mut b := 0
  for i in [:128] do
    if n.testBit i then a := a ||| ((2^128-1) <<< (128*i))
    b := b ||| (n <<< (128*i))
  return mkApp3 (mkConst ``Plane.mk) (mkRawNatLit n) (mkRawNatLit a) (mkRawNatLit b)

end Cube5.NetStamp.Rows

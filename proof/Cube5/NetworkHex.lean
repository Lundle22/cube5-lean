import Cube5.NetworkGame
import Lean

namespace Cube5.Network
open Lean Lean.Elab Lean.Elab.Term

/-- Decode a compact numeral. All edges and bits are checked by defend. -/
elab "hexValue% " s:str : term => do
  let mut n := 0
  for c in s.getString.toList do
    let digit := if c.isDigit then c.toNat - '0'.toNat else c.toNat + 10 - 'a'.toNat
    if digit ≥ 16 then throwError "Invalid hexadecimal digit"
    n := 16*n + digit
  return mkRawNatLit n

end Cube5.Network

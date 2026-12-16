import Cube5.TriGrid
import Lean

open Lean Lean.Elab Lean.Elab.Term
namespace Cube5.TriGrid
/-- A compact numeral for the union of the indicated triples. The proof
    checks the resulting numeral against all leaf statements in the kernel. -/
elab "gridNum% " s:str : term => do
  let mut result := 0
  for t in s.getString.splitOn ";" do
    let mut bags : List (List Cell) := []
    for bag in t.splitOn "/" do
      let mut cells : List Cell := []
      for id in bag.splitOn "," do
        let some p := id.toNat? | throwError "Bad cell id"
        if h : p < 125 then cells := ⟨p,h⟩ :: cells
        else throwError "Cell is outside the cube"
      bags := cells :: bags
    result := result ||| mask bags
  return mkRawNatLit result
end Cube5.TriGrid

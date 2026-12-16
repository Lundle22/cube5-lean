import Cube5.QuietViews

namespace Cube5.QuietPlans
open Lean Lean.Elab Lean.Elab.Term NetStamp

/-- Expand only the indices. Every strategy and every subset test still goes to the kernel. -/
elab "schedule% " s:str : term => do
  let makeList (typ : Expr) (es : List Expr) :=
    es.foldr (fun x y => mkApp3 (Lean.mkConst ``List.cons [.zero]) typ x y)
      (Lean.mkApp (Lean.mkConst ``List.nil [.zero]) typ)
  let ty := Lean.mkConst ``Device
  let view := Lean.mkConst ``View
  let list := Lean.mkApp (Lean.mkConst ``List [.zero]) ty
  let pair := mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) view list
  let mut groups := #[]
  for part in s.getString.splitOn "|" do
    match part.splitOn " " with
    | tag :: names =>
      let v := Lean.mkConst (Name.str `Cube5.QuietPlans ("symm" ++ tag))
      let rows := names.map fun i => Lean.mkConst (Name.str `Cube5.QuietPlans ("device" ++ i))
      let rowList := makeList ty rows
      groups := groups.push (mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero]) view list v rowList)
    | [] => throwError "Empty group"
  return makeList pair groups.toList

theorem covered (a b c : Cell) (expected : Nat) (ds : Batch)
    (pass : Nat.land expected (collect a b c ds) = expected) : SafePair a b c expected := by
  intro i j h
  apply collected a b c ds
  change expected &&& collect a b c ds = expected at pass
  rw [← pass,Nat.testBit_and,Bool.and_eq_true] at h
  exact h.2

end Cube5.QuietPlans
#print axioms Cube5.QuietPlans.covered

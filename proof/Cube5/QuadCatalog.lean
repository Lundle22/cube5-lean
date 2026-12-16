import Cube5.QuadMask
import Lean

namespace Cube5.QuadMask
open Packed Delay

def Catalog (xs ys : List Cell) (ms : List Nat) := ∀ m ∈ ms, Cert xs ys m

def project (p q : Cell) : List Nat → Nat
  | [] => 0
  | m :: rest => slice m p q ||| project p q rest

theorem applyAll {xs ys : List Cell} {ms : List Nat}
    (book : Catalog xs ys ms) (p q : Cell) : Covers xs ys p q (project p q ms) := by
  induction ms with
  | nil =>
    intro r u h
    simp [project] at h
  | cons m ms ih =>
    exact union (select (book m List.mem_cons_self) p q)
      (ih (fun t ht => book t (List.mem_cons_of_mem m ht)))

def Spare (ms : List Nat) (p q r u : Cell) : Prop :=
  ∃ m ∈ ms, (slice m p q).testBit (atPair r u) = true

theorem serve {xs ys : List Cell} {ms : List Nat}
    (book : Catalog xs ys ms) {p q r u : Cell}
    (yes : Spare ms p q r u) :
    Answer (On (u :: r :: q :: p :: xs)) (On ys) := by
  obtain ⟨m,mem,hit⟩ := yes
  obtain ⟨z,a,b,s⟩ := select (book m mem) p q r u hit
  exact .inr ⟨z,⟨a,b⟩,by rwa [put_on]⟩

theorem prepend {xs ys : List Cell} {m : Nat} {ms : List Nat}
    (a : Cert xs ys m) (b : Catalog xs ys ms) : Catalog xs ys (m :: ms) := by
  intro n hit
  rcases List.mem_cons.mp hit with rfl | old
  · exact a
  exact b _ old

theorem join {xs ys : List Cell} {ns ms : List Nat}
    (a : Catalog xs ys ns) (b : Catalog xs ys ms) : Catalog xs ys (ns ++ ms) := by
  intro n hit
  exact (List.mem_append.mp hit).elim (a _) (b _)

open Lean Lean.Elab Lean.Elab.Term
/-- The elaborator supplies a numeral. The kernel checks it using lift. -/
elab "pairGrid% " s:str : term => do
  let mut bags : List (List Cell) := []
  for bag in s.getString.splitOn "/" do
    let mut cells : List Cell := []
    for id in bag.splitOn "," do
      let some p := id.toNat? | throwError "Bad cell id"
      if h : p < 125 then cells := ⟨p,h⟩ :: cells
      else throwError "Cell is outside the cube"
    bags := cells :: bags
  return mkRawNatLit (grid bags)

end Cube5.QuadMask

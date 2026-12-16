import Cube5.SharpBook

namespace Cube5.CenterTriangle.Sharp.Seat
open Delay

abbrev base : List Cell := [31,62,104]
abbrev before : List Cell := [24,91,33,0]
abbrev choices : List Cell := [41,83,20]

def cover (q : Cell) (xs : List Cell) : Prop :=
  (∃ i ∈ xs, i ∈ starts) ∧ (q ≠ 41 → 41 ∈ xs) ∧ (q = 20 → 83 ∈ xs)

abbrev Row := Cell × Cell × List Cell

def records : List Row := [
  (41,2,[32,92,122]),
  (41,4,[29,54,79]),
  (41,5,[57,83,109]),
  (41,6,[56,81,106]),
  (41,10,[36,88,114]),
  (41,12,[37,87,112]),
  (41,14,[38,86,110]),
  (41,22,[42,82,102]),
  (41,25,[37,43,49]),
  (41,29,[4,54,79]),
  (41,32,[2,92,122]),
  (41,36,[10,88,114]),
  (41,37,[12,87,112]),
  (41,37,[25,43,49]),
  (41,38,[14,86,110]),
  (41,42,[22,82,102]),
  (41,43,[25,37,49]),
  (41,49,[25,37,43]),
  (41,50,[56,68,74]),
  (41,52,[57,67,72]),
  (41,54,[4,29,79]),
  (41,54,[58,66,70]),
  (41,56,[6,81,106]),
  (41,56,[50,68,74]),
  (41,57,[5,83,109]),
  (41,57,[52,67,72]),
  (41,58,[54,66,70]),
  (41,60,[61,63,64]),
  (41,61,[60,63,64]),
  (41,63,[60,61,64]),
  (41,64,[60,61,63]),
  (41,66,[54,58,70]),
  (41,67,[52,57,72]),
  (41,68,[50,56,74]),
  (41,70,[54,58,66]),
  (41,72,[52,57,67]),
  (41,74,[50,56,68]),
  (41,79,[4,29,54]),
  (41,81,[6,56,106]),
  (41,82,[22,42,102]),
  (41,83,[5,57,109]),
  (41,86,[14,38,110]),
  (41,87,[12,37,112]),
  (41,88,[10,36,114]),
  (41,92,[2,32,122]),
  (41,100,[101,102,103]),
  (41,101,[100,102,103]),
  (41,102,[22,42,82]),
  (41,102,[100,101,103]),
  (41,103,[100,101,102]),
  (41,106,[6,56,81]),
  (41,109,[5,57,83]),
  (41,109,[114,119,124]),
  (41,110,[14,38,86]),
  (41,112,[12,37,87]),
  (41,114,[10,36,88]),
  (41,114,[109,119,124]),
  (41,119,[109,114,124]),
  (41,122,[2,32,92]),
  (83,26,[36,41,46]),
  (83,36,[26,41,46]),
  (83,46,[26,36,41])]

def Case (e : Row) : Prop :=
  Safe (On (e.2.2 ++ base)) (On (e.2.1 :: e.1 :: before))

abbrev AllCases := ∀ e ∈ records, Case e

def loose (l : List Cell) := l.filter fun i => i ∉ base
def remain (l : List Cell) (h : Cell) := (loose l).erase h

theorem threeFree : ∀ l ∈ lines, (∀ i ∈ l, i ∉ before) → 3 ≤ (loose l).length := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem fourFree : ∀ q ∈ choices, ∀ l ∈ lines,
    (∀ i ∈ l, i ∉ q :: before) → 4 ≤ (loose l).length := by
  decide +kernel

def listed (q h : Cell) (xs : List Cell) : Bool :=
  records.any (fun e => decide
    (e.1 = q ∧ e.2.1 = h ∧ e.2.2.Nodup ∧ e.2.2.length = 3 ∧ ∀ i ∈ e.2.2, i ∈ xs))

def active (q : Cell) (xs : List Cell) : Bool :=
  (xs.any fun i => decide (i ∈ starts)) &&
    decide ((q ≠ 41 → 41 ∈ xs) ∧ (q = 20 → 83 ∈ xs))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 5000000 in
theorem classify : ∀ q ∈ choices, ∀ l ∈ lines, ∀ h ∈ l,
    (∀ i ∈ l, i ∉ q :: before) → (remain l h).length = 3 →
    active q (remain l h) = true → listed q h (remain l h) = true := by
  decide +kernel


end Cube5.CenterTriangle.Sharp.Seat

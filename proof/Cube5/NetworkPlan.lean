import Cube5.NetworkHex

namespace Cube5.Network
open Packed

structure Plan where
  g : Wiring
  roots : List Cell
  ws : List Nat

def Sound (p : Plan) := Responds [31,62,104] [112,41,24,91,33,0] p.g p.roots p.ws
def Proven (plans : List Plan) := ∀ p ∈ plans, Sound p
def Covers (plans : List Plan) (ds : List Cell) :=
  ∃ p ∈ plans, ds ⊆ (p.ws.flatMap (Packed.slots catalog) ++ p.roots) ∧ Independent p.g ds

theorem provide {plans : List Plan} (h : Proven plans) {ds : List Cell} (ok : Covers plans ds) :
    Delay.Answer (On (ds ++ [31,62,104])) (On [112,41,24,91,33,0]) := by
  obtain ⟨p,mem,inc,free⟩ := ok
  exact h _ mem ds inc free

theorem add {p : Plan} {ps : List Plan} (one : Sound p) (rest : Proven ps) :
    Proven (p :: ps) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | early
  · exact one
  exact rest _ early

theorem join {ps qs : List Plan} (a : Proven ps) (b : Proven qs) : Proven (ps ++ qs) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (a i) (b i)

end Cube5.Network

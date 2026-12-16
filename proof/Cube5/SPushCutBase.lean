import Cube5.SPushCore
import Cube5.SPushNetCore
import Cube5.NetworkPairs
import Cube5.Defenses

noncomputable section

namespace Cube5.SPushCut
open Packed Delay Outside QuadMask

abbrev freeCells := (List.finRange 125).filter fun p => p ∉ ([93,31,124,0,62] : List Cell)

theorem free_iff (p : Cell) : p ∈ freeCells ↔ p ≠ 93 ∧ ¬ full p := by
    simp only [freeCells, List.mem_filter, in_board, true_and, decide_eq_true_eq]
    simp [full, Enter.base, On, Put, or_comm, or_left_comm, or_assoc, and_comm, and_left_comm, and_assoc]

structure Move where
    f : Cell → Cell
    g : Cell → Cell
    iso : LineAutomorphism f g
    fixed : full ∘ f = full
    same : f 93 = 93

def digit (b : Nat) (p : Cell) : Cell := ⟨(b >>> (7*p.val)) % 128 % 125, by omega⟩

def IsMove (a b : Nat) :=
    let f := digit a
    let g := digit b
    f 93 = 93 ∧ (∀ i ∈ List.finRange 125, g (f i) = i ∧ f (g i) = i ∧
        (f i ∈ ([31,124,0,62] : List Cell) ↔ i ∈ ([31,124,0,62] : List Cell))) ∧
    (∀ l ∈ lines, lineMask (l.map f) ∈ lines.map lineMask ∧ lineMask (l.map g) ∈ lines.map lineMask)

instance (a b : Nat) : Decidable (IsMove a b) := by unfold IsMove; dsimp; infer_instance

noncomputable def make (a b : Nat) (h : IsMove a b) : Move := by
    have inv := h.2.1
    have keeps := h.2.2
    have maps (f : Cell → Cell) (ok : ∀ l ∈ lines, lineMask (l.map f) ∈ lines.map lineMask) :
            MapsLines f := by
        intro l hl
        obtain ⟨r,hr,eq⟩ := List.mem_map.mp (ok l hl)
        exact ⟨r,hr,fun i => by rw [← lineMask_spec,← lineMask_spec,eq]⟩
    refine ⟨digit a,digit b,⟨fun i => (inv i (in_board i)).1,fun i => (inv i (in_board i)).2.1,
        maps _ (fun l hl => (keeps l hl).1), maps _ (fun l hl => (keeps l hl).2)⟩,?_,h.1⟩
    rw [show full = On [31,124,0,62] from put_on [124,0,62] 31]
    exact funext fun i => propext (inv i (in_board i)).2.2

theorem Move.back (t : Move) : full ∘ t.g = full := by
    funext i
    have h := congrFun t.fixed (t.g i)
    simp only [Function.comp_apply,t.iso.right] at h
    exact h.symm

noncomputable def Move.inv (t : Move) : Move :=
    ⟨t.g,t.f,t.iso.symm,t.back, by
        have eq := t.iso.left 93
        rwa [t.same] at eq⟩

theorem Move.answer (t : Move) {a : Marks} (h : Answer a full) : Answer (a ∘ t.f) full := by
    rw [← t.fixed]
    rcases h with no | ⟨z,free,safe⟩
    · exact .inl fun i hi => no (t.f i) hi
    refine .inr ⟨t.g z, ?_, ?_⟩
    · change Free a full (t.f (t.g z))
      rwa [t.iso.right]
    rw [t.iso.put,t.iso.right]
    exact safe.relabel t.iso

def marks (xs : List Cell) := On (xs ++ [93])

theorem Move.map (t : Move) (xs : List Cell) : marks (xs.map t.f) ∘ t.f = marks xs := by
    funext i
    have same (p q : Cell) : t.f p = t.f q ↔ p = q :=
        ⟨fun h => by simpa only [t.iso.left] using congrArg t.g h, congrArg t.f⟩
    have eq : t.f i = 93 ↔ i = 93 := by simpa only [t.same] using same i 93
    simp [marks, On, same, eq]

theorem Move.pull (t : Move) (xs : List Cell) : marks xs ∘ t.g = marks (xs.map t.f) := by
    funext i
    have h := congrFun (t.map xs) (t.g i)
    simp only [Function.comp_apply,t.iso.right] at h
    exact h.symm

def OpenPair (x y : Cell) (m : Nat) := ∀ r u : Cell, m.testBit (atPair r u) = true →
    ¬ Win (marks [u,r,y,x]) → Answer (marks [u,r,y,x]) full

variable {x y r u : Cell} {m n : Nat}

theorem merge (a : OpenPair x y m) (b : OpenPair x y n) : OpenPair x y (m ||| n) := by
    intro r u h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (a r u) (b r u)

theorem vacant (x y : Cell) : OpenPair x y 0 := by simp [OpenPair]

def Hard (xs : List Cell) :=
    xs.length = 4 ∧ xs.Nodup ∧ xs ⊆ freeCells ∧ ¬ Win (marks xs) ∧ ¬ Answer (marks xs) full

theorem Move.hard (t : Move) {xs : List Cell} (h : Hard xs) : Hard (xs.map t.f) := by
    obtain ⟨len,nd,sub,nowin,no⟩ := h
    refine ⟨by simp [len], nd.map t.f (fun i j ne e => ne (by simpa only [t.iso.left] using congrArg t.g e)), ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      obtain ⟨ne,off⟩ := (free_iff i).mp (sub hi)
      refine (free_iff _).mpr ⟨?_,fun b => off ?_⟩
      · intro eq
        exact ne (by simpa only [t.iso.left] using congrArg t.g (eq.trans t.same.symm))
      · change (full ∘ t.f) i at b
        rwa [t.fixed] at b
    · exact fun win => nowin (by rw [← t.map xs]; exact (t.iso.win _).mpr win)
    · exact fun a => no (by rw [← t.map xs]; exact t.answer a)


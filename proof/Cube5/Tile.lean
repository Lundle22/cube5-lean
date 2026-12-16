import Cube5.Pools
import Cube5.Relabel

namespace Cube5.Packed

/-- A library of proved local defenses numbered from zero. -/
structure Library where
  get : Nat → Targets
  size : Nat → Nat
  proofs : ∀ i, Guarded (get i)
  bounds : ∀ i p, Uses (get i) p → p.val < size i

/-- Ten bits select the local pattern. Each remaining seven-bit field
    places one cell of the local pattern in the large board. -/
def pick (word n : Nat) : Cell :=
  ⟨((word >>> (10 + 7*n)) &&& 127) % 125, Nat.mod_lt _ (by decide)⟩

def slots (lib : Library) (word : Nat) : List Cell :=
  (List.range (lib.size (word &&& 1023))).map (pick word)

def placed (lib : Library) (word : Nat) : Targets :=
  (lib.get (word &&& 1023)).map fun t => t.map (fun p => pick word p.val)

def unique : List Cell → Bool
  | [] => true
  | p :: ps => !(lineMask ps).testBit p.val && unique ps

theorem unique_sound {ps : List Cell} (ok : unique ps = true) : ps.Nodup := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rw [unique, Bool.and_eq_true] at ok
    refine List.nodup_cons.mpr ⟨?_, ih ok.2⟩
    intro h
    have a := (lineMask_spec p ps).mpr h
    simp [a] at ok

private theorem map_injective (f : Nat → Cell) {ns : List Nat}
    (clean : (ns.map f).Nodup) (x : Nat) (hx : x ∈ ns) (y : Nat) (hy : y ∈ ns)
    (eq : f x = f y) : x = y := by
  induction ns with
  | nil => simp at hx
  | cons z ns ih =>
    rw [List.map_cons, List.nodup_cons] at clean
    rcases List.mem_cons.mp hx with rfl | a <;> rcases List.mem_cons.mp hy with rfl | b
    · rfl
    · exact False.elim (clean.1 (List.mem_map.mpr ⟨y, b, eq.symm⟩))
    · exact False.elim (clean.1 (List.mem_map.mpr ⟨x, a, eq⟩))
    · exact ih clean.2 a b

theorem applyPattern (lib : Library) (word : Nat)
    (ok : unique (slots lib word) = true) :
    Solid (lineMask (slots lib word)) (matched (placed lib word)) := by
  let i := word &&& 1023
  have inj (p : Cell) (hp : Uses (lib.get i) p) (q : Cell) (hq : Uses (lib.get i) q)
      (eq : pick word p.val = pick word q.val) : p = q := by
    have nodup := unique_sound ok
    unfold slots at nodup
    have inj' := map_injective (pick word) nodup
    exact Fin.ext (inj' _ (List.mem_range.mpr (lib.bounds i p hp))
      _ (List.mem_range.mpr (lib.bounds i q hq)) eq)
  refine single ((lib.proofs i).relabel (fun p => pick word p.val) inj) ?_
  rintro p ⟨t, ht, hp⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (lineMask_spec _ _).mpr (List.mem_map.mpr
    ⟨q.val, List.mem_range.mpr (lib.bounds i q ⟨s, hs, hq⟩), rfl⟩)

/-- Every tile takes exclusive cells. The final two bit tests check
    separation from the attacker and inclusion of every winning line. -/
def scan (lib : Library) (a b ob : Nat) : List Nat → Nat → Nat → Bool
  | [], s, e => a &&& (s ||| b) == 0 && (ob ||| e) == 2^109 - 1
  | w :: ws, s, e =>
    let cells := slots lib w
    let z := lineMask cells
    unique cells && (s &&& z == 0) &&
      scan lib a b ob ws (s ||| z) (e ||| matched (placed lib w))

theorem scan_sound {lib : Library} {xs ys : List Cell} {ws : List Nat} {s e : Nat}
    (prior : Solid s e)
    (pass : scan lib (lineMask xs) (lineMask ys) (blocked ys) ws s e = true) :
    Safe (On xs) (On ys) := by
  induction ws generalizing s e with
  | nil =>
    simp only [scan, Bool.and_eq_true, beq_iff_eq] at pass
    exact prior.safe pass.1 pass.2
  | cons w ws ih =>
    simp only [scan, Bool.and_eq_true, beq_iff_eq] at pass
    exact ih (prior.join (applyPattern lib w pass.1.1) pass.1.2) pass.2

def accepts (lib : Library) (xs ys : List Cell) (ws : List Nat) : Bool :=
  scan lib (lineMask xs) (lineMask ys) (blocked ys) ws 0 0

theorem accepts_sound {lib : Library} {xs ys : List Cell} {ws : List Nat}
    (pass : accepts lib xs ys ws = true) : Safe (On xs) (On ys) :=
  scan_sound Solid.empty pass

end Cube5.Packed

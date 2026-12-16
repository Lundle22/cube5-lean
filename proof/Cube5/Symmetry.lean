import Cube5.Strategy

namespace Cube5

def MapsLines (f : Cell → Cell) : Prop :=
  ∀ l ∈ lines, ∃ r ∈ lines, ∀ p, p ∈ r ↔ p ∈ l.map f

/-- A cell permutation and its inverse map each line to a line, ignoring order. -/
structure LineAutomorphism (f g : Cell → Cell) : Prop where
  left : ∀ i, g (f i) = i
  right : ∀ i, f (g i) = i
  forward : MapsLines f
  backward : MapsLines g

variable {f g : Cell → Cell}

theorem LineAutomorphism.identity : LineAutomorphism id id := by
  have keep : MapsLines id := fun l hl => ⟨l, hl, by simp⟩
  exact ⟨fun _ => rfl, fun _ => rfl, keep, keep⟩

theorem LineAutomorphism.symm (u : LineAutomorphism f g) : LineAutomorphism g f :=
  ⟨u.right, u.left, u.backward, u.forward⟩

theorem MapsLines.comp {h : Cell → Cell} (first : MapsLines f) (second : MapsLines h) :
    MapsLines (f ∘ h) := by
  intro l hl
  obtain ⟨r, hr, er⟩ := second l hl
  obtain ⟨s, hs, es⟩ := first r hr
  refine ⟨s, hs, ?_⟩
  intro p
  rw [es, ← List.map_map]
  simp only [List.mem_map, er]

theorem LineAutomorphism.comp {h k : Cell → Cell} (u : LineAutomorphism f g)
    (v : LineAutomorphism h k) : LineAutomorphism (f ∘ h) (k ∘ g) :=
  ⟨by simp [u.left, v.left], by simp [u.right, v.right],
    u.forward.comp v.forward, v.backward.comp u.backward⟩

private theorem send_win (preserve : MapsLines f)
    {a : Marks} (h : Win (a ∘ f)) : Win a := by
  obtain ⟨l, hl, fill⟩ := h
  obtain ⟨r, hr, mem⟩ := preserve l hl
  refine ⟨r, hr, ?_⟩
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ((mem i).mp hi)
  exact fill j hj

theorem LineAutomorphism.win (u : LineAutomorphism f g) (a : Marks) :
    Win (a ∘ f) ↔ Win a := by
  refine ⟨send_win u.forward, ?_⟩
  intro h
  apply send_win u.backward
  have e : (a ∘ f) ∘ g = a := by
    funext i
    simp [u.right]
  rwa [e]

theorem LineAutomorphism.put (u : LineAutomorphism f g) (a : Marks) (p : Cell) :
    Put (a ∘ f) p = Put a (f p) ∘ f := by
  funext i
  apply propext
  refine or_congr ⟨congrArg f, ?_⟩ Iff.rfl
  intro e
  simpa only [u.left] using congrArg g e

theorem Survive.relabel {n : Nat} {a b : Marks} (h : Survive n a b)
    (u : LineAutomorphism f g) : Survive n (a ∘ f) (b ∘ f) := by
  induction n generalizing a b with
  | zero => exact fun won => h ((u.win a).mp won)
  | succ n ih =>
    obtain ⟨clear, won | step⟩ := h
    · exact ⟨fun w => clear ((u.win a).mp w), .inl ((u.win b).mpr won)⟩
    refine ⟨fun w => clear ((u.win a).mp w), .inr ?_⟩
    intro p free
    obtain ⟨safe, future⟩ := step (f p) free
    rw [u.put a p]
    refine ⟨fun w => safe ((u.win _).mp w), ?_⟩
    rcases future with full | ⟨q, hq, cont⟩
    · exact .inl fun j hj => full (f j) hj
    refine .inr ⟨g q, ?_, ?_⟩
    · change Free (Put a (f p)) b (f (g q))
      rwa [u.right]
    · rw [u.put b (g q), u.right]
      exact ih cont

theorem Safe.relabel {a b : Marks} (h : Safe a b) (u : LineAutomorphism f g) :
    Safe (a ∘ f) (b ∘ f) := fun n => (h n).relabel u

inductive CubeMove where
  | flipX | flipY | flipZ | swapXY | swapYZ | layers | inner

private def x (p : Cell) : Nat := p.val % 5
private def y (p : Cell) : Nat := (p.val / 5) % 5
private def z (p : Cell) : Nat := p.val / 25

private def cell (i j k : Nat) : Cell := ⟨(i + 5 * j + 25 * k) % 125, by omega⟩

-- The same permutation of the five layers is used on every axis.
-- It commutes with reversal, so both orientations of a diagonal are preserved.
private def switch : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 3 => 4
  | 4 => 3
  | i => i

private def innerLayer : Nat → Nat
  | 1 => 3
  | 3 => 1
  | i => i

namespace CubeMove

def act (m : CubeMove) (p : Cell) : Cell :=
  match m with
  | .flipX => cell (4 - x p) (y p) (z p)
  | .flipY => cell (x p) (4 - y p) (z p)
  | .flipZ => cell (x p) (y p) (4 - z p)
  | .swapXY => cell (y p) (x p) (z p)
  | .swapYZ => cell (x p) (z p) (y p)
  | .layers => cell (switch (x p)) (switch (y p)) (switch (z p))
  | .inner => cell (innerLayer (x p)) (innerLayer (y p)) (innerLayer (z p))

set_option maxHeartbeats 3000000 in
private theorem checked (m : CubeMove) :
    act m 62 = 62 ∧ (∀ i ∈ List.finRange 125, act m (act m i) = i) ∧
    (∀ l ∈ lines, lineMask (l.map (act m)) ∈ lines.map lineMask) := by
  cases m <;> decide +kernel

theorem center (m : CubeMove) : act m 62 = 62 := (checked m).1

theorem symmetry (m : CubeMove) : LineAutomorphism (act m) (act m) := by
  obtain ⟨_, twice, preserves⟩ := checked m
  have inv (i : Cell) := twice i (in_board i)
  have keep : MapsLines (act m) := by
    intro l hl
    obtain ⟨r, hr, mask⟩ := List.mem_map.mp (preserves l hl)
    exact ⟨r, hr, fun i => by rw [← lineMask_spec, ← lineMask_spec, mask]⟩
  exact ⟨inv, inv, keep, keep⟩

end CubeMove

private def defended (p : Cell) : Prop := Safe (Put Vacant p) (Put Vacant 62)

private theorem return_move (m : CubeMove) (p : Cell)
    (h : defended (m.act p)) : defended p := by
  unfold defended at *
  have fixed : Put Vacant 62 ∘ m.act = Put Vacant 62 := by
    simpa only [m.center] using (m.symmetry.put Vacant 62).symm
  have pulled := h.relabel m.symmetry
  rw [fixed, ← m.symmetry.put] at pulled
  exact pulled

private def countLayer (n : Nat) (p : Cell) : Nat :=
  [x p, y p, z p].count n

private abbrev Stage := (Cell → Bool) × CubeMove

-- Reflect into the nearest octant. Exchange layers when ones outnumber zeros,
-- then sort the three coordinates in descending order.
private def stages : List Stage :=
  [(fun p => decide (x p > 2), .flipX),
   (fun p => decide (y p > 2), .flipY),
   (fun p => decide (z p > 2), .flipZ),
   (fun p => decide (countLayer 1 p > countLayer 0 p), .layers),
   (fun p => decide (x p < y p), .swapXY),
   (fun p => decide (y p < z p), .swapYZ),
   (fun p => decide (x p < y p), .swapXY)]

private def runStages : List Stage → Cell → Cell
  | [], p => p
  | (test, m) :: rest, p => runStages rest (if test p then m.act p else p)

private theorem return_stages (ss : List Stage) (p : Cell) :
    defended (runStages ss p) → defended p := by
  induction ss generalizing p with
  | nil => exact id
  | cons s rest ih =>
    obtain ⟨test, m⟩ := s
    rw [runStages]
    split
    · exact fun h => return_move m p (ih _ h)
    · exact ih p

def openingRepresentatives : List Cell := [0, 1, 2, 7, 12]

def openingRepresentative (p : Cell) : Cell := runStages stages p

set_option maxHeartbeats 2000000 in
theorem openingRepresentative_mem (p : Cell) (ne : p ≠ 62) :
    openingRepresentative p ∈ openingRepresentatives := by
  have all : ∀ i ∈ List.finRange 125, i ≠ 62 →
      openingRepresentative i ∈ openingRepresentatives := by decide +kernel
  exact all p (in_board p) ne

theorem outside_iff_five :
    (∀ p : Cell, p ≠ 62 → Safe (Put Vacant p) (Put Vacant 62)) ↔
    ∀ p ∈ openingRepresentatives, Safe (Put Vacant p) (Put Vacant 62) := by
  constructor
  · intro h p hp
    have outside : ∀ i ∈ openingRepresentatives, i ≠ 62 := by decide +kernel
    exact h p (outside p hp)
  · intro h p ne
    exact return_stages stages p (h _ (openingRepresentative_mem p ne))

end Cube5

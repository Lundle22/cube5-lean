import Cube5.Twin
import Cube5.Certificate

namespace Cube5.Twin

def Request (a b : Marks) (n : Nat) : Prop :=
  (n = 2 → Safe a b) ∧ (n = 3 → Defend a b)

/-- Two earlier X5 positions absorb the 690 extensions from two-hit lines.
    The remaining 22 individual X6 positions come from one-hit lines. -/
def Delayed : Prop :=
  ∀ r ∈ rows, Request (On (fixed ++ r.2)) (Put MainFour r.1) r.2.length

private theorem pull {f : Cell → Cell} {xs ys : List Cell}
    (s : Stable f) (forward : ∀ i ∈ xs, f i ∈ ys) (back : ∀ j ∈ ys, j ∈ xs.map f) :
    On (fixed ++ ys) ∘ f = On (fixed ++ xs) := by
  obtain ⟨⟨g, iso⟩, _, init⟩ := s
  funext i
  apply propext
  change f i ∈ fixed ++ ys ↔ i ∈ fixed ++ xs
  rw [List.mem_append, List.mem_append]
  have stable' : f i ∈ fixed ↔ i ∈ fixed := iff_of_eq (congrFun init i)
  refine or_congr stable' ⟨?_, forward i⟩
  intro h
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp (back (f i) h)
  have equal : j = i := by simpa only [iso.left] using congrArg g eq
  rwa [← equal]

private theorem through {f : Cell → Cell} {xs ys : List Cell} {h : Cell}
    (s : Stable f) (forward : ∀ i ∈ xs, f i ∈ ys) (back : ∀ j ∈ ys, j ∈ xs.map f)
    {n : Nat} (ok : Request (On (fixed ++ ys)) (Put MainFour (f h)) n) :
    Request (On (fixed ++ xs)) (Put MainFour h) n := by
  obtain ⟨g, iso⟩ := s.1
  have changeB : Put MainFour (f h) ∘ f = Put MainFour h := by rw [← iso.put, s.2.1]
  have changeA := pull s forward back
  constructor
  · intro len
    have d := (ok.1 len).relabel iso
    rwa [changeA, changeB] at d
  · intro len
    have d := transfer iso (ok.2 len)
    rwa [changeA, changeB] at d

private theorem same {xs ys : List Cell} (nd : xs.Nodup)
    (sub : xs ⊆ ys) (len : xs.length = ys.length) : On xs = On ys := by
  funext i
  apply propext
  refine ⟨fun h => sub h, ?_⟩
  intro hi
  by_cases hit : i ∈ xs
  · exact hit
  have little : ∀ j ∈ xs, j ∈ ys.erase i := by
    intro j hj
    have ne : j ≠ i := by rintro rfl; exact hit hj
    exact (List.mem_erase_of_ne ne).mpr (sub hj)
  have bound := cover_length nd little
  have hy : i ∈ ys := hi
  rw [List.length_erase_of_mem hy] at bound
  have pos := List.length_pos_of_mem hy
  omega

private theorem extend {xs ys : List Cell} {h : Cell} (s : CenterSet MainFour ys)
    (gap : Delay.Gap (On ys) MainFour h) (sub : xs ⊆ ys) (nd : xs.Nodup)
    (len : ys.length = 6) (nx : xs.length = 5) (safe : Safe (On xs) (Put MainFour h)) :
    Defend (On ys) (Put MainFour h) := by
  have escape : ∃ p ∈ ys, p ∉ xs := by
    apply Classical.byContradiction
    intro none
    have b := cover_length (xs := xs) s.distinct
      (fun p hp => Classical.byContradiction (fun bad => none ⟨p,hp,bad⟩))
    omega
  obtain ⟨p, hp, out⟩ := escape
  have free : Free (On xs) (Put MainFour h) p :=
    ⟨out, fun t => t.elim (fun e => gap.1.1 (e ▸ hp)) (s.apart p hp)⟩
  have equal : Put (On xs) p = On ys := by
    rw [put_on]
    apply same (List.nodup_cons.mpr ⟨out, nd⟩)
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | old
      · exact hp
      · exact sub old
    · simp [len, nx]
  have unfinished : ¬ Win (Put MainFour h) := by
    have no : Quiet (On [83,100,91,0]) (On []) := Certificate.protected_quiet (by decide +kernel)
    exact no h ⟨gap.1.2, by simp [On]⟩
  have cont := (safe.step unfinished free).2
  rw [equal] at cont
  rcases cont with full | answer
  · have bad : ∀ i ∈ List.finRange 125, i ∈ ys ++ [h,83,100,91,0] := by
      intro i _
      by_cases h' : i ∈ ys
      · exact List.mem_append_left _ h'
      have marked : Put MainFour h i := Classical.byContradiction (fun b => full i ⟨h',b⟩)
      exact List.mem_append_right ys (List.mem_cons.mpr marked)
    have impossible := cover_length (l := List.finRange 125) (by decide +kernel) bad
    simp [len] at impossible
  · exact answer

theorem recover (cases : Delayed) {ys : List Cell} (s : CenterSet MainFour ys)
    (hx : 64 ∈ ys) (hy : 72 ∈ ys) (size : ys.length = 6) {h : Cell}
    (sole : Delay.SoleGap (On ys) MainFour h) :
    Defend (On ys) (Put MainFour h) := by
  have base : fixed ⊆ ys := by
    intro i hit
    simp only [fixed, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact s.center
    · exact hx
    · exact hy
  have gap := sole.1
  obtain ⟨l, hl, fill⟩ := gap.2
  have hole : h ∈ l := by
    by_cases t : h ∈ l
    · exact t
    exact False.elim (s.clear ⟨l, hl, fun i hi =>
      (fill i hi).resolve_left (by rintro rfl; exact t hi)⟩)
  have apart (i : Cell) (hi : i ∈ l) : ¬ MainFour i := by
    rcases fill i hi with rfl | own
    · exact gap.1.2
    · exact s.apart i own
  let xs := fixed ++ extra l h
  have clean (i : Cell) (hi : i ∈ extra l h) : i ∈ l ∧ i ≠ h ∧ i ∉ fixed := by
    simpa [extra] using hi
  have nd : xs.Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨by decide, (line_cells l hl).2.filter _, ?_⟩
    intro i hi j hj eq
    exact (clean j hj).2.2 (eq ▸ hi)
  have sub : xs ⊆ ys := by
    intro i hi
    rcases List.mem_append.mp hi with a | b
    · exact base a
    · exact (fill i (clean i b).1).resolve_left (clean i b).2.1
  have len : xs.length = 3 + (extra l h).length := by simp [xs, fixed]; omega
  have cap := cover_length nd (fun _ hi => sub hi)
  have route := routing l hl apart h hole (fun hit => gap.1.1 (base hit))
  unfold Fits at route
  dsimp only at route
  rcases route with big | ⟨f, mf, r, mr, eq, sameSize, forward, back⟩
  · omega
  have next := cases r mr
  rw [← eq, ← sameSize] at next
  have ok := through (stable mf) forward back next
  have shape : ∀ r ∈ rows, r.2.length = 2 ∨ r.2.length = 3 := by decide +kernel
  rcases shape r mr with two | three
  · exact extend s gap sub nd size (by omega) (ok.1 (by omega))
  · rw [← same nd sub (by omega)]
    exact ok.2 (by omega)

end Cube5.Twin

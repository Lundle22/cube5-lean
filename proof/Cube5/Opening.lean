import Cube5.Bound

namespace Cube5

def On (xs : List Cell) : Marks := fun p => p ∈ xs

@[simp] theorem put_on (xs : List Cell) (p : Cell) :
    Put (On xs) p = On (p :: xs) := by
  funext i
  exact propext List.mem_cons.symm

@[simp] theorem one_on (p : Cell) : One p = On [p] := by
  funext i
  simp [One, Put, Vacant, On]

theorem on_short {xs : List Cell} (h : xs.length < 5) : ¬ Win (On xs) :=
  short_no_win (xs := xs) (fun _ hi => hi) h

/-- The response is fixed before the next attacker move. -/
theorem short_step {xs ys : List Cell} (h : xs.length ≤ 3)
    (step : ∀ p, p ∉ xs → p ∉ ys →
      ∃ q, q ∉ p :: xs ∧ q ∉ ys ∧ Safe (On (p :: xs)) (On (q :: ys))) :
    Safe (On xs) (On ys) := by
  apply Safe.of_step (on_short (by omega))
  right
  intro p hp
  obtain ⟨q, hq, gq, cont⟩ := step p hp.1 hp.2
  rw [put_on]
  refine ⟨on_short (by rw [List.length_cons]; omega), .inr ⟨q, ⟨hq, gq⟩, ?_⟩⟩
  rw [put_on]
  exact cont

/-- X has the center and O has cell 0. Read only X's second move. -/
def CenterSecond (x : Cell) : Cell :=
  if x = 41 ∨ x = 91 then 33 else
  if x = 20 ∨ x = 81 then 41 else
  if x = 100 then 43 else 91

def OutsideSecond (p x : Cell) : Cell :=
  if 0 ≠ p ∧ 0 ≠ x then 0 else
  if 124 ≠ p ∧ 124 ≠ x then 124 else 31

theorem center_second_legal (x : Cell) :
    CenterSecond x ∉ [x, 62] ∧ CenterSecond x ∉ [0] := by
  unfold CenterSecond
  split
  · rename_i h
    rcases h with rfl | rfl <;> decide
  split
  · rename_i h
    rcases h with rfl | rfl <;> decide
  split
  · rename_i h; subst x; decide
  · rename_i h₁ _ _
    exact ⟨fun m => h₁ (.inr ((List.mem_cons.mp m).resolve_right (by decide)).symm), by decide⟩

theorem outside_second_legal (p x : Cell) :
    OutsideSecond p x ∉ [x, p] ∧ OutsideSecond p x ∉ [62] := by
  unfold OutsideSecond
  split
  · rename_i h
    simp [h.1, h.2]
  split
  · rename_i h
    simp [h.1, h.2]
  · rename_i h₁ h₂
    have eq : 0 = p ∨ 0 = x := by
      by_cases e : 0 = p
      · exact .inl e
      · exact .inr (Decidable.byContradiction (fun ne => h₁ ⟨e, ne⟩))
    have er : 124 = p ∨ 124 = x := by
      by_cases e : 124 = p
      · exact .inl e
      · exact .inr (Decidable.byContradiction (fun ne => h₂ ⟨e, ne⟩))
    rcases eq with rfl | rfl <;> rcases er with h | h <;>
      first | exact False.elim ((by decide : (124 : Cell) ≠ 0) h) | rw [← h]; decide

/-- All remaining O decisions begin at the third turn or later. -/
def OutsideTwo (p : Cell) : Prop :=
  ∀ x : Cell, x ∉ [p] → x ∉ [62] → Safe (On [x,p]) (On [OutsideSecond p x,62])

theorem outside_from_two {p : Cell} (branch : OutsideTwo p) :
    Safe (One p) (One 62) := by
  rw [one_on, one_on]
  apply short_step (by simp)
  intro x hx ox
  exact ⟨_, (outside_second_legal p x).1, (outside_second_legal p x).2, branch x hx ox⟩

/-- O's first three cells are 0, s, t. Cells u and v are reserved as
    alternatives for O's fourth move. -/
def Three (s t u v : Cell) : Prop :=
  ∀ x y : Cell, [y,x,62].Nodup → x ∉ [0,s,t,u,v] → y ∉ [0,s,t,u,v] →
    Safe (On [y,x,62]) (On [t,s,0])

/-- Two disjoint triples give O a choice after seeing X's third move. -/
def Routes (s x : Cell) : Prop :=
  ∀ y : Cell, ∃ t u v, Three s t u v ∧ x ∉ [t,u,v] ∧ y ∉ [t,u,v] ∧ t ∉ [0,s,62]

theorem routes_of_two {s x t u v d e f : Cell}
    (left : Three s t u v) (right : Three s d e f)
    (good : t ∉ [0,s,62] ∧ d ∉ [0,s,62] ∧ ∀ z ∈ [t,u,v], z ∉ [d,e,f])
    (hx : x ∉ [t,u,v] ∧ x ∉ [d,e,f]) : Routes s x := by
  intro y
  by_cases hit : y ∈ [t,u,v]
  · exact ⟨_, _, _, right, hx.2, good.2.2 y hit, good.2.1⟩
  · exact ⟨_, _, _, left, hx.1, hit, good.1⟩

theorem center_from_routes (routes : ∀ x, Routes (CenterSecond x) x) :
    CenterDefense := by
  unfold CenterDefense
  rw [one_on, one_on]
  apply short_step (by simp)
  intro x hx ox
  have good := center_second_legal x
  refine ⟨_, good.1, good.2, short_step (by simp) ?_⟩
  intro y hy oy
  obtain ⟨t, u, v, after, xavoid, yavoid, distinct⟩ := routes x y
  have a := after x y
  simp only [List.mem_cons, List.not_mem_nil, or_false, List.nodup_cons,
    List.nodup_nil, and_true, not_or] at hx ox hy oy xavoid yavoid distinct good a ⊢
  exact ⟨t, ⟨Ne.symm yavoid.1, Ne.symm xavoid.1, distinct.2.2⟩,
    ⟨distinct.2.1, distinct.1⟩, a ⟨hy,hx,id⟩ ⟨ox, Ne.symm good.1.1, xavoid⟩
      ⟨oy.2, oy.1, yavoid⟩⟩

end Cube5

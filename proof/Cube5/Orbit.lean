import Cube5.Next

namespace Cube5.Orbit
open AxisNext Outside

abbrev rank (xs : List Cell) : Nat := (xs.map fun p => 2 ^ p.val).sum

/-- Compare only with boards in the same family and with the same defender.
    Every transformation used here must preserve all winning lines. -/
def Minimum (family : List Cell → Prop) (b : Marks) (xs : List Cell) : Prop :=
  ∀ ys, family ys → ∀ f g, LineAutomorphism f g → b ∘ f = b →
    On ys ∘ f = On xs → rank xs ≤ rank ys

def Reduced (family : List Cell → Prop) (b : Marks) : Prop :=
  ∀ xs, family xs → Minimum family b xs → Safe (On xs) b

theorem expand {family : List Cell → Prop} {b : Marks} (given : Reduced family b)
    (xs : List Cell) (ok : family xs) : Safe (On xs) b := by
  induction xs using WellFounded.induction (measure rank).wf with
  | h xs smaller =>
    by_cases minimal : Minimum family b xs
    · exact given xs ok minimal
    apply Classical.byContradiction
    intro bad
    apply minimal
    intro ys member f g sym same relabel
    apply Nat.le_of_not_gt
    intro strict
    have ans : Safe (On ys) b := smaller ys strict member
    have result := ans.relabel sym
    rw [same, relabel] at result
    exact bad result

abbrev centerFive (xs : List Cell) : Prop :=
  CenterSet (Put MainFour 64) xs ∧ xs.length = 5 ∧ Quiet (On xs) (Put MainFour 64)

abbrev centerFour (xs : List Cell) : Prop :=
  CenterSet alt xs ∧ 83 ∈ xs ∧ xs.length = 4 ∧ Quiet (On xs) alt

def side (fixed : List Cell) (b : Marks) (xs : List Cell) : Prop :=
  xs.length = 4 ∧ xs.Nodup ∧ fixed ⊆ xs ∧ (∀ i ∈ xs, ¬ b i) ∧ Quiet (On xs) b

structure Sides : Prop where
  one : Reduced (side [93] full) full
  twoInner : Reduced (side [31,93] (Put base 33)) (Put base 33)
  mixed : Reduced (side [124,93] (Put other 33)) (Put other 33)

theorem outside {fixed : List Cell} {b : Marks}
    (h : Reduced (side fixed b) b) : QuietStart fixed b :=
  fun xs size nd has sep quiet => expand h xs ⟨size,nd,has,sep,quiet⟩

abbrev twins (xs : List Cell) : Prop :=
  CenterSet MainFour xs ∧ 64 ∈ xs ∧ 72 ∈ xs ∧ xs.length = 5 ∧ Quiet (On xs) MainFour

structure TwinOpening : Prop where
  replies : ∀ xs, twins xs → Minimum twins MainFour xs → Twin.Defend (On xs) MainFour
  delayed : Hinge.Plan

theorem transfer {a b : Marks} {f g : Cell → Cell}
    (d : Twin.Defend a b) (sym : LineAutomorphism f g) : Twin.Defend (a ∘ f) (b ∘ f) := by
  obtain ⟨v,free,future⟩ := d
  refine ⟨g v, ?_, ?_⟩
  · change Free a b (f (g v))
    rwa [sym.right]
  rw [sym.put b (g v), sym.right]
  exact future.relabel sym

theorem twinQuiet (plan : TwinOpening) : TwinQuiet := by
  intro xs s has64 has72 size quiet
  have ok : twins xs := ⟨s,has64,has72,size,quiet⟩
  clear s has64 has72 size quiet
  induction xs using WellFounded.induction (measure rank).wf with
  | h xs smaller =>
    by_cases minimal : Minimum twins MainFour xs
    · exact plan.replies xs ok minimal
    apply Classical.byContradiction
    intro bad
    apply minimal
    intro ys member f g sym same relabel
    apply Nat.le_of_not_gt
    intro strict
    have ans : Twin.Defend (On ys) MainFour := smaller ys strict member
    have result := transfer ans sym
    rw [same, relabel] at result
    exact bad result

theorem draw_of_representatives (main : Reduced centerFive (Put MainFour 64))
    (both : TwinOpening) (altPlan : Reduced centerFour alt)
    (outer : Sides) : ∀ p, DrawAt p :=
  Next.draw_of_rest
    (fun xs s size quiet => expand main xs ⟨s,size,quiet⟩)
    (twinQuiet both) (Next.recover_earlier both.delayed)
    (fun xs s has size quiet => expand altPlan xs ⟨s,has,size,quiet⟩)
    ⟨outside outer.one, outside outer.twoInner, outside outer.mixed⟩

end Cube5.Orbit

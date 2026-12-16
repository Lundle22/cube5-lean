import Cube5.FamilyOpenOrbit
import Cube5.Exchange

namespace Cube5.FamilyCut

open Orbit AxisNext

/-- Each sample supplies its entire family, including nonsampled orbits.
    The proof uses only the fixed cells required by that family. -/
theorem mainAll {pick : List Cell → Prop} (design : Exchange.Design 4 pick)
    (book : Reduced (Exchange.Sample [62] (Put MainFour 64) 4 pick) (Put MainFour 64)) :
    Reduced centerFive (Put MainFour 64) := by
  rintro xs ⟨s,size,quiet⟩ _
  refine Exchange.cover (by decide) design book
    ⟨size,s.distinct,?_,s.apart,quiet⟩ s.clear
  intro i hi
  obtain rfl := List.mem_singleton.mp hi
  exact s.center

theorem alternateAll {pick : List Cell → Prop} (design : Exchange.Design 2 pick)
    (book : Reduced (Exchange.Sample [62,83] alt 2 pick) alt) : Reduced centerFour alt := by
  rintro xs ⟨s,hit,size,quiet⟩ _
  refine Exchange.cover (by decide) design book
    ⟨size,s.distinct,?_,s.apart,quiet⟩ s.clear
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl
  · exact s.center
  · exact hit

theorem outerAll {pick : List Cell → Prop} (design : Exchange.Design 3 pick)
    (book : Reduced (Exchange.Sample [93] Outside.full 3 pick) Outside.full) :
    Reduced (side [93] Outside.full) Outside.full := by
  rintro xs ⟨size,nd,sub,apart,quiet⟩ _
  exact Exchange.cover (by decide) design book ⟨size,nd,sub,apart,quiet⟩
    (on_short (by omega))

theorem draw {five alt one : List Cell → Prop}
    (f : Exchange.Design 4 five) (a : Exchange.Design 2 alt) (o : Exchange.Design 3 one)
    (main : Orbit.Reduced (Exchange.Sample [62] (Put MainFour 64) 4 five) (Put MainFour 64))
    (both : Orbit.TwinOpening)
    (alternate : Orbit.Reduced (Exchange.Sample [62,83] AxisNext.alt 2 alt) AxisNext.alt)
    (outer : Orbit.Reduced (Exchange.Sample [93] Outside.full 3 one) Outside.full)
    (mix : FamilyOpen.ReducedChoices FamilyOpen.mixed Outside.other) :
    ∀ p, DrawAt p := by
  have mainCases : QuietFive :=
    fun xs s size quiet => expand (mainAll f main) xs ⟨s,size,quiet⟩
  have altCases : QuietFour :=
    fun xs s has size quiet => expand (alternateAll a alternate) xs ⟨s,has,size,quiet⟩
  have bothCases : Twin := twins_of_cases (twinQuiet both)
    (Next.complete_delayed (Next.recover_earlier both.delayed))
  exact draw_of_branches
    (center_of_cases (AxisNext.five mainCases) bothCases (AxisNext.four altCases))
    (FamilyOpen.outside_of_representatives (outerAll o outer) mix)

end Cube5.FamilyCut


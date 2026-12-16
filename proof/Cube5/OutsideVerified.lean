import Cube5.SPushCutComplete
import Cube5.Progress

namespace Cube5.OutsideVerified

theorem defense : OutsideDefense := Progress.noncenter SPushCut.complete

theorem cannot_win (p : Cell) (off : p ≠ 62) : ¬ FirstCanForceAfter p := by
  rintro (w | ⟨_,all⟩)
  · exact one_no_win p w
  exact safe_iff_no_force.mp (defense p off) (all 62 (by simpa [Reply,off] using reply_legal p))

theorem center_nonloss : ¬ SecondCanForceAfter 62 := by
  apply safe_iff_no_force.mp
  apply Safe.of_step vacant_no_win
  right
  intro p hp
  have off : p ≠ 62 := fun h => hp.2 (.inl h)
  obtain ⟨q,hq⟩ : ∃ q, Free (One p) (One 62) q := by
    by_cases h : p = 0
    · subst p
      exact ⟨1,by unfold Free One Put Vacant; decide⟩
    exact ⟨0,fun t => h (t.resolve_right id).symm,by unfold One Put Vacant; decide⟩
  exact ⟨one_no_win p,.inr ⟨q,hq,(defense p off).more_defense (fun _ h => .inr h)⟩⟩

theorem draw_iff_center : (∀ p, DrawAt p) ↔ ¬ FirstCanForceAfter 62 := by
  refine ⟨fun h => (h 62).1,fun no => ?_⟩
  apply every_opening_draws
  apply strategy_of_replies
  intro p
  by_cases off : p ≠ 62
  · exact ⟨62,by simpa [Reply,off] using reply_legal p,defense p off⟩
  have eq : p = 62 := Classical.byContradiction off
  subst p
  apply Classical.byContradiction
  intro none
  refine no (.inr ⟨⟨0,reply_legal 62⟩,?_⟩)
  intro q free
  exact Classical.byContradiction (fun h => none ⟨q,free,safe_iff_no_force.mpr h⟩)

end Cube5.OutsideVerified
#print axioms Cube5.OutsideVerified.defense
#print axioms Cube5.OutsideVerified.cannot_win
#print axioms Cube5.OutsideVerified.center_nonloss
#print axioms Cube5.OutsideVerified.draw_iff_center


import Cube5.Pattern

namespace Cube5.Pattern.Fast

private theorem inj_lookup {xs : Targets} {cs : List Cell} (nd : cs.Nodup)
    (fit : ∀ a ∈ xs.flatten, a.val < cs.length) :
    ∀ i ∈ xs.flatten, ∀ j ∈ xs.flatten, lookup cs i = lookup cs j → i = j := by
  intro i hi j hj eq
  have lt := fit i hi
  have gt := fit j hj
  simp only [lookup, List.getElem?_eq_getElem lt, List.getElem?_eq_getElem gt, Option.getD_some] at eq
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exact False.elim ((List.pairwise_iff_getElem.mp nd _ _ lt gt h) eq)
  · exact h
  · exact False.elim ((List.pairwise_iff_getElem.mp nd _ _ gt lt h) eq.symm)

def Correct (ts : Targets) (s : Step) : Prop :=
  s.reply ≠ s.attack ∧ Uses ts s.reply ∧
    s.cells.Nodup ∧ (∀ i ∈ s.child.flatten, i.val < s.cells.length) ∧
    ∀ t ∈ Residual ts s.attack s.reply, ∃ r ∈ s.child, ∀ i ∈ r, lookup s.cells i ∈ t

instance (ts : Targets) (s : Step) : Decidable (Correct ts s) := by
  unfold Correct Uses
  infer_instance

def Check (ts : Targets) (steps : List Step) : Prop :=
  TwoHoles ts ∧ (∀ p ∈ ts.flatten, ∃ s ∈ steps, s.attack = p) ∧
    ∀ s ∈ steps, Correct ts s

instance (ts : Targets) (steps : List Step) : Decidable (Check ts steps) := by
  unfold Check TwoHoles
  infer_instance

theorem certify (ts : Targets) (steps : List Step) (ok : Check ts steps) : Guarded ts := by
  apply Guarded.ofStep ok.1
  intro p hp
  obtain ⟨s, hs, rfl⟩ := ok.2.1 p (List.mem_flatten.mpr hp)
  obtain ⟨diff, used, nd, fit, mapped⟩ := ok.2.2 s hs
  exact ⟨_, diff, used, s.certified.transfer (lookup s.cells) ⟨inj_lookup nd fit, mapped⟩⟩

end Cube5.Pattern.Fast

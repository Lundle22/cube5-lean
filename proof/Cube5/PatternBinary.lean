import Cube5.PatternFast

namespace Cube5.Pattern.Binary

def rowOK (ts : Targets) (s : Step) : Bool :=
  decide (s.reply ≠ s.attack) &&
    (ts.any fun t => t.contains s.reply) &&
    decide s.cells.Nodup &&
    (s.child.flatten.all fun i => decide (i.val < s.cells.length)) &&
    (Residual ts s.attack s.reply).all fun t =>
      s.child.any fun r => r.all fun i => t.contains (lookup s.cells i)

def valid (ts : Targets) (steps : List Step) : Bool :=
  (ts.all fun t => t.any fun i => t.any fun j => decide (i ≠ j)) &&
    (ts.flatten.all fun p => steps.any fun s => s.attack == p) &&
    steps.all (rowOK ts)

theorem certify (ts : Targets) (steps : List Step) (ok : valid ts steps = true) :
    Guarded ts := by
  apply Fast.certify ts steps
  simp only [valid, rowOK, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    List.contains_iff_mem, decide_eq_true_eq, beq_iff_eq] at ok
  refine ⟨ok.1.1, ok.1.2, ?_⟩
  intro s hs
  obtain ⟨⟨⟨⟨ne, used⟩, nd⟩, fit⟩, cover⟩ := ok.2 s hs
  exact ⟨ne, used, nd, fit, cover⟩

end Cube5.Pattern.Binary

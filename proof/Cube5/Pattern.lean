import Cube5.Local

namespace Cube5

namespace Pattern

/-- Each actual target contains a mapped target. Extra actual cells may be
    ignored. Injectivity is needed only on the support of the template. -/
def Maps (ts us : Targets) (f : Cell → Cell) : Prop :=
  (∀ i ∈ ts.flatten, ∀ j ∈ ts.flatten, f i = f j → i = j) ∧
    ∀ t ∈ us, ∃ s ∈ ts, ∀ i ∈ s, f i ∈ t

instance (ts us : Targets) (f : Cell → Cell) : Decidable (Maps ts us f) := by
  unfold Maps
  infer_instance

variable {ts us : Targets} {f : Cell → Cell} {x p q : Cell}

theorem holes (h : Guarded ts) (m : Maps ts us f) : TwoHoles us := by
  intro t ht
  obtain ⟨s, hs, sub⟩ := m.2 t ht
  obtain ⟨i, hi, j, hj, ne⟩ := h.holes s hs
  exact ⟨_, sub i hi, _, sub j hj, fun e =>
    ne (m.1 i (List.mem_flatten.mpr ⟨s,hs,hi⟩) j (List.mem_flatten.mpr ⟨s,hs,hj⟩) e)⟩

private theorem previous (h : x ∈ (Residual ts p q).flatten) : x ∈ ts.flatten := by
  obtain ⟨s, hs, hit⟩ := List.mem_flatten.mp h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact List.mem_flatten.mpr ⟨t, (List.mem_filter.mp ht).1, (List.mem_filter.mp hit).1⟩

private theorem alternative (room : TwoHoles us) (hp : Uses us p) :
    ∃ q, q ≠ p ∧ Uses us q := by
  obtain ⟨t, ht, _⟩ := hp
  obtain ⟨i, hi, j, hj, ne⟩ := room t ht
  by_cases eq : i = p
  · subst i
    exact ⟨j, Ne.symm ne, t, ht, hj⟩
  · exact ⟨i, eq, t, ht, hi⟩

private theorem continueGame (h : Guarded ts) (m : Maps ts us f) (hp : Uses us p) :
    ∃ q, q ≠ p ∧ Uses us q ∧ ∃ rs, Guarded rs ∧ Maps rs (Residual us p q) f := by
  obtain ⟨r, diff, used⟩ := alternative (holes h m) hp
  by_cases present : ∃ x ∈ ts.flatten, f x = p
  · obtain ⟨x, hx, rfl⟩ := present
    obtain ⟨y, ne, hy, child⟩ := h.reply (p := x) (List.mem_flatten.mp hx)
    have away : f y ≠ f x := fun e => ne (m.1 y (List.mem_flatten.mpr hy) x hx e)
    obtain ⟨z, nz, uz, choose⟩ : ∃ z, z ≠ f x ∧ Uses us z ∧ (Uses us (f y) → z = f y) := by
      by_cases real : Uses us (f y)
      · exact ⟨_, away, real, fun _ => rfl⟩
      · exact ⟨_, diff, used, fun hit => False.elim (real hit)⟩
    refine ⟨z, nz, uz, _, child, fun i hi j hj => m.1 i (previous hi) j (previous hj), ?_⟩
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨mem, miss⟩ := List.mem_filter.mp hu
    obtain ⟨s, hs, sub⟩ := m.2 u mem
    have clear : y ∉ s := by
      intro hit
      have actual := sub y hit
      have eq := choose ⟨u, mem, actual⟩
      exact of_decide_eq_true miss (eq.symm ▸ actual)
    refine ⟨_, List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, decide_eq_true clear⟩, rfl⟩, ?_⟩
    intro i hi
    obtain ⟨inside, other⟩ := List.mem_filter.mp hi
    refine List.mem_filter.mpr ⟨sub i inside, decide_eq_true ?_⟩
    exact fun eq => of_decide_eq_true other (m.1 i (List.mem_flatten.mpr ⟨s,hs,inside⟩) x hx eq)
  · refine ⟨r, diff, used, ts, h, m.1, ?_⟩
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨s, hs, sub⟩ := m.2 u (List.mem_filter.mp hu).1
    refine ⟨s, hs, ?_⟩
    intro i hi
    exact List.mem_filter.mpr ⟨sub i hi, decide_eq_true (fun e =>
      present ⟨i, List.mem_flatten.mpr ⟨s,hs,hi⟩, e⟩)⟩

def rule (f : Cell → Cell) : LocalRule where
  valid us := ∃ ts, Guarded ts ∧ Maps ts us f
  holes := by rintro us ⟨_, h, m⟩; exact holes h m
  reply := by rintro us ⟨_, h, m⟩ p hp; exact continueGame h m hp

end Pattern

theorem Guarded.transfer {ts us : Targets} (h : Guarded ts) (f : Cell → Cell)
    (good : Pattern.Maps ts us f) : Guarded us := ⟨Pattern.rule f, ts, h, good⟩

namespace Pattern

structure Step where
  attack : Cell
  reply : Cell
  child : Targets
  cells : List Cell
  certified : Guarded child

def lookup (cs : List Cell) (x : Cell) : Cell := cs[x.val]?.getD 0

def Correct (ts : Targets) (s : Step) : Prop :=
  s.reply ≠ s.attack ∧ Uses ts s.reply ∧
    Maps s.child (Residual ts s.attack s.reply) (lookup s.cells)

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
  obtain ⟨diff, used, mapped⟩ := ok.2.2 s hs
  exact ⟨_, diff, used, s.certified.transfer _ mapped⟩

end Pattern
end Cube5

import Cube5.Four
import Cube5.Symmetry

namespace Cube5

/-- Shared conditions on the continuing X sets. -/
structure CenterSet (b : Marks) (xs : List Cell) : Prop where
  distinct : xs.Nodup
  center : 62 ∈ xs
  apart : ∀ i ∈ xs, ¬ b i
  clear : ¬ Win (On xs)

def FiveAt (b : Marks) : Prop :=
  ∀ xs, CenterSet b xs →
    (xs.length = 5 → Quiet (On xs) b → Safe (On xs) b) ∧
    (xs.length = 6 → ∀ h, Delay.SoleGap (On xs) b h → Safe (On xs) (Put b h))

/-- If both preferences are taken then the fallback can choose an O5 move
    on a quiet X5 board. After the delayed block it must honor that block. -/
def BothTaken (b : Marks) (u v : Cell) : Prop :=
  ∀ xs, CenterSet b xs → u ∈ xs → v ∈ xs →
    (xs.length = 5 → Quiet (On xs) b →
      ∃ q, Free (On xs) b q ∧ Safe (On xs) (Put b q)) ∧
    (xs.length = 6 → ∀ h, Delay.SoleGap (On xs) b h → 
      ∃ q, Free (On xs) (Put b h) q ∧ Safe (On xs) (Put (Put b h) q))

def MainFour : Marks := On [83, 100, 91, 0]
def Five : Prop := FiveAt (Put MainFour 64)
def Twin : Prop := BothTaken MainFour 64 72

namespace Five

variable {xs : List Cell} {b : Marks} {u v h p : Cell}

private theorem extend (s : CenterSet b xs) (hp : Free (On xs) b p)
    (clear : ¬ Win (On (p :: xs))) : CenterSet b (p :: xs) := by
  refine ⟨List.nodup_cons.mpr ⟨hp.1, s.distinct⟩, List.mem_cons_of_mem _ s.center, ?_, clear⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl | old
  · exact hp.2
  · exact s.apart i old

private theorem add (s : CenterSet b xs) (fresh : h ∉ xs) : CenterSet (Put b h) xs := by
  refine ⟨s.distinct, s.center, ?_, s.clear⟩
  intro i hi hit
  exact hit.elim (fun eq => fresh (eq ▸ hi)) (s.apart i hi)

private theorem unique (s : CenterSet b xs) (size : xs.length ≤ 6)
    (g : Delay.Gap (On xs) b h) : Delay.SoleGap (On xs) b h :=
  ⟨g, fun _ other => gap_unique (fun _ hit => hit) size other.1.1 g.1.1 other.2 g.2 s.clear⟩

/-- The gap h is already blocked. Play the missing reference cell. -/
private theorem restore (next : FiveAt (Put b u)) (s : CenterSet b xs)
    (size : xs.length = 6) (gap : Delay.Gap (On xs) b h)
    (fresh : u ∉ xs) (legal : ¬ b u) (diff : h ≠ u) :
    ∃ q, Free (On xs) (Put b h) q ∧ Safe (On xs) (Put (Put b h) q) := by
  refine ⟨u, ⟨fresh, fun hit => hit.elim (Ne.symm diff) legal⟩, ?_⟩
  have eq : Put (Put b h) u = Put (Put b u) h := funext fun _ => propext or_left_comm
  rw [eq]
  have more := add s fresh
  apply (next xs more).2 size h
  exact unique more (by omega) ⟨⟨gap.1.1, fun hit => hit.elim diff gap.1.2⟩, gap.2⟩

/-- The same lemma handles an earlier delayed block and a new X5 threat.
    Recompute the preference after X6, including a theft of the first cell. -/
theorem after_block (one : FiveAt (Put b u)) (two : FiveAt (Put b v))
    (fallback : BothTaken b u v) (fu : ¬ b u) (fv : ¬ b v)
    (s : CenterSet b xs) (size : xs.length = 5) (gap : Delay.SoleGap (On xs) b h) :
    Safe (On xs) (Put b h) := by
  have quiet : Quiet (On xs) (Put b h) := fun _ hp => gap.block hp
  by_cases hu : h = u
  · subst h
    exact (one xs (add s gap.1.1.1)).1 size quiet
  by_cases hv : h = v
  · subst h
    exact (two xs (add s gap.1.1.1)).1 size quiet
  apply Safe.of_step s.clear
  right
  intro p hp
  have now := quiet p hp
  rw [put_on] at now ⊢
  have s' := extend s (p := p) ⟨hp.1, fun hit => hp.2 (.inr hit)⟩ now
  have size' : (p :: xs).length = 6 := by simp [size]
  have old : Delay.Gap (On (p :: xs)) b h := by
    have ne : h ≠ p := fun eq => hp.2 (.inl eq.symm)
    refine ⟨⟨fun hit => (List.mem_cons.mp hit).elim ne gap.1.1.1, gap.1.1.2⟩, ?_⟩
    exact win_mono (fun _ hit => hit.imp_right (List.mem_cons_of_mem p)) gap.1.2
  by_cases first : u ∈ p :: xs
  · by_cases second : v ∈ p :: xs
    · have safe := (fallback _ s' first second).2 size' h (unique s' (by omega) old)
      exact ⟨now, .inr safe⟩
    · exact ⟨now, .inr (restore two s' size' old second fv hv)⟩
  · exact ⟨now, .inr (restore one s' size' old first fu hu)⟩

theorem play (one : FiveAt (Put b u)) (two : FiveAt (Put b v))
    (fallback : BothTaken b u v) (fu : ¬ b u) (fv : ¬ b v)
    (s : CenterSet b xs) (size : xs.length = 5) :
    ∃ q, Free (On xs) b q ∧ Safe (On xs) (Put b q) := by
  by_cases danger : ∃ h, Delay.Gap (On xs) b h
  · obtain ⟨h, g⟩ := danger
    exact ⟨h, g.1, after_block one two fallback fu fv s size (unique s (by omega) g)⟩
  have quiet : Quiet (On xs) b := fun i free win => danger ⟨i, free, win⟩
  have keep (z : Cell) : Quiet (On xs) (Put b z) :=
    fun i hi => quiet i ⟨hi.1, fun hit => hi.2 (.inr hit)⟩
  by_cases first : u ∈ xs
  · by_cases second : v ∈ xs
    · exact (fallback xs s first second).1 size quiet
    · exact ⟨v, ⟨second, fv⟩, (two xs (add s second)).1 size (keep v)⟩
  · exact ⟨u, ⟨first, fu⟩, (one xs (add s first)).1 size (keep u)⟩

private theorem transfer {f : Cell → Cell} (sym : LineAutomorphism f f)
    (fix : f 62 = 62) (other : FiveAt (b ∘ f)) : FiveAt b := by
  intro xs s
  have inv (a : Marks) : (a ∘ f) ∘ f = a := by funext i; simp [sym.left]
  have mapped : On (xs.map f) = On xs ∘ f := by
    funext i
    apply propext
    simp only [On, Function.comp_apply, List.mem_map]
    exact ⟨by rintro ⟨j, hj, rfl⟩; rwa [sym.left], fun h => ⟨f i, h, sym.left i⟩⟩
  have s' : CenterSet (b ∘ f) (xs.map f) := by
    constructor
    · apply List.pairwise_map.mpr
      exact s.distinct.imp (fun {i j} ne eq => ne (by simpa only [sym.left] using congrArg f eq))
    · exact List.mem_map.mpr ⟨62, s.center, fix⟩
    · intro i hi
      change On (xs.map f) i at hi
      rw [mapped] at hi
      exact s.apart (f i) hi
    · rw [mapped, sym.win]
      exact s.clear
  have defn := other _ s'
  rw [mapped, List.length_map] at defn
  constructor
  · intro size quiet
    have q : Quiet (On xs ∘ f) (b ∘ f) := by
      intro p hp
      rw [sym.put, sym.win]
      exact quiet (f p) hp
    simpa only [inv] using ((defn.1 size q).relabel sym)
  · intro size h gap
    have g : Delay.Gap (On xs ∘ f) (b ∘ f) (f h) := by
      constructor
      · change Free (On xs) b (f (f h))
        rw [sym.left]
        exact gap.1.1
      · rw [sym.put, sym.left, sym.win]
        exact gap.1.2
    have sole : Delay.SoleGap (On xs ∘ f) (b ∘ f) (f h) := by
      refine ⟨g, ?_⟩
      intro p gp
      have w := gp.2
      rw [sym.put, sym.win] at w
      have eq := gap.2 (f p) ⟨gp.1, w⟩
      simpa only [sym.left] using congrArg f eq
    have out := defn.2 size _ sole
    rw [sym.put, sym.left] at out
    simpa only [inv] using out.relabel sym

theorem swapped (five : Five) : FiveAt (Put MainFour 72) := by
  apply transfer CubeMove.swapXY.symmetry CubeMove.swapXY.center
  have eq : Put MainFour 72 ∘ CubeMove.swapXY.act = Put MainFour 64 := by
    funext i
    apply propext
    have test : ∀ j ∈ List.finRange 125,
        Put MainFour 72 (CubeMove.swapXY.act j) ↔ Put MainFour 64 j := by
      unfold Put MainFour On
      decide +kernel
    exact test i (in_board i)
  rw [eq]
  exact five

end Five

theorem four_of_five (five : Five) (twin : Twin) : Four 83 := by
  intro xs nd center _ fresh apart
  have u : ¬ MainFour 64 := by unfold MainFour On; decide
  have v : ¬ MainFour 72 := by unfold MainFour On; decide
  have disjoint : ∀ i ∈ xs, ¬ MainFour i :=
    fun i hi hit => (List.mem_cons.mp hit).elim (fun eq => fresh (eq ▸ hi)) (apart i hi)
  have one : FiveAt (Put MainFour 64) := five
  have two := Five.swapped five
  constructor
  · intro size quiet
    have clear : ¬ Win (On xs) := on_short (by omega)
    apply Safe.of_step clear
    right
    intro p hp
    have now := quiet p hp
    rw [put_on] at now ⊢
    have s : CenterSet MainFour xs := ⟨nd, center, disjoint, clear⟩
    exact ⟨now, .inr (Five.play one two twin u v (Five.extend s hp now) (by simp [size]))⟩
  · intro size clear h gap
    exact Five.after_block one two twin u v ⟨nd, center, disjoint, clear⟩ size gap

end Cube5

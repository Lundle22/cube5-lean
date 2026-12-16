import Cube5.CenterPushThreat
import Cube5.Certificate

namespace Cube5.Triangle

abbrev Row := List Cell
abbrev Links := Cell → Cell → Prop
abbrev Claims := Cell → Row → Prop

/-- Unreserved slots may be shared by lines meeting opposite ends
    of a reserved pair. Several different slots may use the same pair. -/
structure Layout (x o : Marks) (link : Links) (slot : Claims) : Prop where
  apart : ∀ p, x p → ¬ o p
  flip : ∀ {p q}, link p q → link q p
  distinct : ∀ {p q}, link p q → p ≠ q
  unique : ∀ {p q r}, link p q → link p r → q = r
  ready : ∀ {p q}, link p q → Free x o p
  line : ∀ {p l}, slot p l → l ∈ lines
  inside : ∀ {p l}, slot p l → p ∈ l
  vacant : ∀ {p l}, slot p l → Free x o p
  disjoint : ∀ {p q l}, slot p l → link p q → False
  other : ∀ {p l}, slot p l → ∃ q, q ≠ p ∧ slot q l
  reuse : ∀ p, (∀ l m, slot p l → slot p m → l = m) ∨
    ∃ u v, link u v ∧ ∀ l, slot p l → u ∈ l ∨ v ∈ l
  cover : ∀ l ∈ lines, (∃ i ∈ l, o i) ∨ (∃ i ∈ l, ∃ j ∈ l, link i j) ∨ ∃ i, slot i l

variable {x o : Marks} {e : Links} {c : Claims} {p q v : Cell}
variable (h : Layout x o e c)
include h

theorem Layout.clear : ¬ Win x := by
  rintro ⟨l,hl,fill⟩
  rcases h.cover _ hl with ⟨i,hi,block⟩ | ⟨i,hi,j,_,pair⟩ | ⟨i,claim⟩
  · exact h.apart _ (fill i hi) block
  · exact (h.ready pair).1 (fill i hi)
  · exact (h.vacant claim).1 (fill i (h.inside claim))

theorem Layout.quiet (fp : Free x o p) : ¬ Win (Put x p) := by
  rintro ⟨l,hl,fill⟩
  have unique {i j} (a : Free x o i) (b : Free x o j) (hi : i ∈ l) (hj : j ∈ l) : i = j :=
    ((fill i hi).resolve_right a.1).trans ((fill j hj).resolve_right b.1).symm
  rcases h.cover _ hl with ⟨i,hi,block⟩ | ⟨i,hi,j,hj,pair⟩ | ⟨i,claim⟩
  · exact (fill i hi).elim (fun eq => fp.2 (eq ▸ block)) (fun m => h.apart _ m block)
  · exact h.distinct pair (unique (h.ready pair) (h.ready (h.flip pair)) hi hj)
  · obtain ⟨j,diff,also⟩ := h.other claim
    exact diff (unique (h.vacant also) (h.vacant claim) (h.inside also) (h.inside claim))

private def kept (e : Links) (q : Cell) : Links := fun i j => e i j ∧ i ≠ q ∧ j ≠ q

private def moved (c : Claims) (p q v : Cell) : Claims :=
  fun i l => q ∉ l ∧ ((i ≠ p ∧ c i l) ∨ (i = v ∧ c p l))

private structure Reply (e : Links) (c : Claims) (p q v : Cell) : Prop where
  forced : ∀ i, e p i → i = q
  bridge : ∀ l, c p l → q ∉ l → e q v ∧ v ∈ l

private theorem choose (p : Cell) (used : (∃ q, e p q) ∨ ∃ l, c p l) :
    ∃ q v, Free (Put x p) o q ∧ Reply e c p q v := by
  rcases used with ⟨q,pair⟩ | ⟨l,s⟩
  · have fq := h.ready (h.flip pair)
    exact ⟨q,p,⟨fun m => m.elim (Ne.symm (h.distinct pair)) fq.1,fq.2⟩,
      fun _ g => h.unique g pair,fun _ a => (h.disjoint a pair).elim⟩
  rcases h.reuse p with alone | ⟨u,v,pair,atEnd⟩
  · obtain ⟨q,diff,t⟩ := h.other s
    have fq := h.vacant t
    exact ⟨q,p,⟨fun m => m.elim diff fq.1,fq.2⟩,fun _ g => (h.disjoint s g).elim,
      fun m sm miss => (miss ((alone l m s sm) ▸ h.inside t)).elim⟩
  have fu := h.ready pair
  exact ⟨u,v,⟨fun m => m.elim (fun a => h.disjoint s (a ▸ pair)) fu.1,fu.2⟩,
    fun _ g => (h.disjoint s g).elim,
    fun m sm miss => ⟨pair,(atEnd m sm).resolve_left miss⟩⟩

private theorem common {i j : Cell} {l m : Row} (a : c i l) (b : c i m)
    (ne : i ≠ j) (jl : j ∈ l) (jm : j ∈ m) : l = m := by
  apply Classical.byContradiction
  intro diff
  exact ne (lines_intersect_at_most_once (h.line a) (h.line b) diff (h.inside a) (h.inside b) jl jm)

private theorem advance (fp : Free x o p) (fq : Free (Put x p) o q) (reply : Reply e c p q v) :
    Layout (Put x p) (Put o q) (kept e q) (moved c p q v) := by
  have noQ {l} (m : q ∉ l) {i} (claim : c i l) : i ≠ q :=
    fun eq => m (eq ▸ h.inside claim)
  have active {i j} (g : kept e q i j) : Free (Put x p) (Put o q) i := by
    have f := h.ready g.1
    exact ⟨fun m => m.elim (fun eq => g.2.2 (reply.forced _ (eq ▸ g.1))) f.1,
      fun m => m.elim g.2.1 f.2⟩
  have transferred {l} (m : q ∉ l) (s : c p l) : e v q := h.flip (reply.bridge l s m).1
  have fresh {l} (m : q ∉ l) (s : c p l) : v ≠ p :=
    fun eq => h.disjoint s (eq ▸ transferred m s)
  have others {l i} (m : q ∉ l) (a : c i l) (ne : i ≠ p) :
      ∃ j, j ≠ i ∧ moved c p q v j l := by
    obtain ⟨j,diff,b⟩ := h.other a
    by_cases eq : j = p
    · subst j
      exact ⟨v,fun eq => h.disjoint a (eq ▸ transferred m b),m,.inr ⟨rfl,b⟩⟩
    exact ⟨j,diff,m,.inl ⟨eq,b⟩⟩
  constructor
  · intro i hi ho
    exact ho.elim (fun eq => fq.1 (eq ▸ hi))
      (fun oi => hi.elim (fun eq => fp.2 (eq ▸ oi)) (fun xi => h.apart _ xi oi))
  · exact fun g => ⟨h.flip g.1,g.2.2,g.2.1⟩
  · exact fun g => h.distinct g.1
  · exact fun g k => h.unique g.1 k.1
  · exact active
  · rintro i l ⟨_,⟨_,a⟩|⟨_,a⟩⟩ <;> exact h.line a
  · rintro i l ⟨m,⟨_,a⟩|⟨rfl,a⟩⟩
    · exact h.inside a
    · exact (reply.bridge l a m).2
  · rintro i l ⟨m,⟨ne,a⟩|⟨rfl,a⟩⟩
    · have old := h.vacant a
      exact ⟨fun z => z.elim ne old.1,fun z => z.elim (noQ m a) old.2⟩
    · have old := h.ready (transferred m a)
      exact ⟨fun z => z.elim (fresh m a) old.1,fun z => z.elim (h.distinct (transferred m a)) old.2⟩
  · rintro i j l ⟨m,⟨_,a⟩|⟨rfl,a⟩⟩ g
    · exact h.disjoint a g.1
    · exact g.2.2 (h.unique g.1 (transferred m a))
  · rintro i l ⟨m,⟨ne,a⟩|⟨rfl,a⟩⟩
    · exact others m a ne
    · obtain ⟨j,diff,b⟩ := h.other a
      exact ⟨j,fun eq => h.disjoint b (eq.symm ▸ transferred m a),m,.inl ⟨diff,b⟩⟩
  · intro i
    by_cases shift : ∃ l, q ∉ l ∧ i = v ∧ c p l
    · obtain ⟨l,m,eqv,a⟩ := shift
      subst i
      have old {w} (now : moved c p q v v w) : c p w ∧ v ∈ w := by
        have t := (now.2.resolve_left fun z => h.disjoint z.2 (transferred m a)).2
        exact ⟨t,(reply.bridge w t now.1).2⟩
      exact .inl (fun _ _ b d => common h (old b).1 (old d).1 (Ne.symm (fresh m a)) (old b).2 (old d).2)
    have old {w} (now : moved c p q v i w) : c i w :=
      (now.2.resolve_right fun z => shift ⟨w,now.1,z⟩).2
    rcases h.reuse i with single | ⟨u,t,g,cover⟩
    · exact .inl (fun _ _ a b => single _ _ (old a) (old b))
    by_cases left : u = q
    · subst u
      left
      intro l m a b
      exact common h (old a) (old b) (fun eq => h.disjoint (old a) (eq.symm ▸ h.flip g))
        ((cover l (old a)).resolve_left a.1) ((cover m (old b)).resolve_left b.1)
    by_cases right : t = q
    · subst t
      left
      intro l m a b
      exact common h (old a) (old b) (fun eq => h.disjoint (old a) (eq.symm ▸ g))
        ((cover l (old a)).resolve_right a.1) ((cover m (old b)).resolve_right b.1)
    exact .inr ⟨u,t,⟨g,left,right⟩,fun l now => cover l (old now)⟩
  · intro l hl
    by_cases hit : q ∈ l
    · exact .inl ⟨q,hit,.inl rfl⟩
    rcases h.cover l hl with ⟨i,hi,old⟩ | ⟨i,hi,j,hj,g⟩ | ⟨i,old⟩
    · exact .inl ⟨i,hi,.inr old⟩
    · exact .inr (.inl ⟨i,hi,j,hj,g,fun eq => hit (eq ▸ hi),fun eq => hit (eq ▸ hj)⟩)
    by_cases eq : i = p
    · subst i
      exact .inr (.inr ⟨v,hit,.inr ⟨rfl,old⟩⟩)
    exact .inr (.inr ⟨i,hit,.inl ⟨eq,old⟩⟩)

theorem Layout.standing : Threat.Standing x o := by
  refine Threat.Standing.of_wider (fun a b => ∃ e c, Layout a b e c)
    ⟨o,⟨e,c,h⟩,fun _ t => t⟩ ?_
  rintro x o ⟨e,c,h⟩
  refine ⟨h.clear,?_⟩
  intro p fp
  refine ⟨h.quiet fp,?_⟩
  by_cases used : (∃ q, e p q) ∨ ∃ l, c p l
  · obtain ⟨q,v,fq,reply⟩ := choose h p used
    exact .inr ⟨q,fq,_,⟨_,_,advance h fp fq reply⟩,fun _ t => t⟩
  by_cases play : ∃ q, Free (Put x p) o q
  · obtain ⟨q,fq⟩ := play
    have pass : Layout (Put x p) o e c := by
      refine {h with apart := ?_,ready := ?_,vacant := ?_}
      · intro i hi
        exact hi.elim (fun eq => eq.symm ▸ fp.2) (h.apart i)
      · intro i j g
        exact ⟨fun a => a.elim (fun eq => used (.inl ⟨j,eq ▸ g⟩)) (h.ready g).1,(h.ready g).2⟩
      · intro i l a
        exact ⟨fun m => m.elim (fun eq => used (.inr ⟨l,eq ▸ a⟩)) (h.vacant a).1,(h.vacant a).2⟩
    exact .inr ⟨q,fq,o,⟨_,_,pass⟩,fun _ z => .inr z⟩
  exact .inl (fun i hi => play ⟨i,hi⟩)

theorem Layout.safe : Safe x o := h.standing.safe

end Cube5.Triangle

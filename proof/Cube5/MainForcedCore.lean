import Cube5.CenterPushNCore
import Cube5.NetStampTripleDone

namespace Cube5.MainForced
open CenterTriangle CenterTriangle.Sharp AxisNext Delay Book NetStamp

abbrev marks : List Cell := [0,24,33,91,104]

def Covers (four : List Cell) (h : Cell) : Prop :=
  ∀ ds : List Cell, ds.Nodup → ds.length = 6 → 62 ∈ ds →
    (∀ i ∈ ds, i ∉ h :: marks) → four ⊆ ds → Safe (On ds) (On (h :: marks))

variable {four ds : List Cell} {h : Cell}

private theorem spare {us : List Cell} (nd : ds.Nodup) (short : us.length < ds.length) :
    ∃ p ∈ ds, p ∉ us := by
  apply Classical.byContradiction
  intro none
  exact Nat.not_le_of_lt short (cover_length nd
    (fun i m => Classical.byContradiction (fun e => none ⟨i,m,e⟩)))

theorem outside (defend : ∀ x, Free (On (62 :: four)) (On (h :: marks)) x →
    Safe (On (x :: 62 :: four)) (On (h :: marks)))
    (check : (62 :: four).Nodup ∧ four.length = 4) : Covers four h := by
  intro ds nd n c free sub
  obtain ⟨p,m,v⟩ := spare (us := 62 :: four) nd (by simp [n,check.2])
  rw [← sameMarks (List.nodup_cons.mpr ⟨v,check.1⟩) (by simp [n,check.2])
    (show p :: 62 :: four ⊆ ds from List.cons_subset.mpr ⟨m,List.cons_subset.mpr ⟨c,sub⟩⟩)]
  exact defend p ⟨v,free p m⟩

theorem inside (defend : Triple.Family four (h :: marks))
    (check : four.Nodup ∧ four.length = 4) : Covers four h := by
  intro ds nd n _ free sub
  obtain ⟨p,m,v⟩ := spare (us := four) nd (by omega)
  obtain ⟨q,t,u⟩ := spare (us := p :: four) nd (by simp [n,check.2])
  rw [← sameMarks (List.nodup_cons.mpr ⟨u,List.nodup_cons.mpr ⟨v,check.1⟩⟩)
    (by simp [n,check.2]) (show q :: p :: four ⊆ ds from
      List.cons_subset.mpr ⟨t,List.cons_subset.mpr ⟨m,sub⟩⟩)]
  exact defend p ⟨v,free _ m⟩ q ⟨u,free _ t⟩

abbrev Pair := List Cell × Cell
abbrev Script := List CubeMove

def Valid (ms : Script) : Prop :=
  act ms 62 = 62 ∧ (∀ i : Cell, act ms i ∈ marks ↔ i ∈ marks)

instance (ms : Script) : Decidable (Valid ms) := by unfold Valid; infer_instance

theorem lift {ms : Script} {us : List Cell} {z : Cell}
    (cover : Covers us z) (good : Valid ms) (eq : act ms h = z)
    (inc : us ⊆ four.map (act ms)) : Covers four h := by
  intro ds nd n c free sub
  obtain ⟨g,s⟩ := reversible ms
  have inject {i j : Cell} (e : act ms i = act ms j) : i = j := by
    simpa only [s.left] using congrArg g e
  have member (i : Cell) : act ms i ∈ z :: marks ↔ i ∈ h :: marks := by
    rw [List.mem_cons,← eq,good.2]
    conv => rhs; rw [List.mem_cons]
    exact or_congr ⟨inject,congrArg _⟩ Iff.rfl
  have nd' : (ds.map (act ms)).Nodup :=
    List.pairwise_map.mpr (nd.imp (fun {_ _} neq e => neq (inject e)))
  have safe := cover (ds.map (act ms)) nd' (by simp [n]) (List.mem_map.mpr ⟨62,c,good.1⟩)
    (by
      intro i hi
      obtain ⟨j,m,rfl⟩ := List.mem_map.mp hi
      exact fun v => free j m ((member _).mp v))
    (fun i hi => by
      obtain ⟨j,m,rfl⟩ := List.mem_map.mp (inc hi)
      exact List.mem_map.mpr ⟨j,sub m,rfl⟩)
  have rev := safe.relabel s
  have left : On (ds.map (act ms)) ∘ act ms = On ds := by
    rw [← on_map s]
    funext i; simp only [Function.comp_apply,s.left]
  have right : On (z :: marks) ∘ act ms = On (h :: marks) :=
    funext (fun i => propext (member i))
  rwa [left,right] at rev

def Covered (book : List Pair) := ∀ c ∈ book, Covers c.1 c.2

def obligations : List Pair :=
  (lines.filter (fun l => decide (∀ i ∈ l, i ∉ marks))).flatMap fun l =>
    ((l.erase 62).map fun h => (l.erase h,h))

def Urgent : Prop :=
  ∀ ds, CenterSet goal ds → ds.length = 6 → ∀ h, Gap (On ds) goal h →
    Safe (On ds) (Put goal h)

def Calm : Prop :=
  ∀ ds, CenterSet goal ds → ds.length = 6 → Quiet (On ds) goal → Answer (On ds) goal

theorem urgent (all : Covered obligations) : Urgent := by
  intro ds s n h gap
  obtain ⟨l,hl,fill⟩ := gap.2
  have live : ∀ i ∈ l, i ∉ marks := by
    intro i hi
    rcases fill _ hi with e|m
    · subst i; exact gap.1.2
    exact s.apart i m
  have contains : h ∈ l := by
    apply Classical.byContradiction
    intro no
    exact s.clear ⟨l,hl,fun i hi => (fill _ hi).resolve_left (fun e => no (e ▸ hi))⟩
  have ne : h ≠ 62 := fun e => gap.1.1 (e.symm ▸ s.center)
  have request : (l.erase h,h) ∈ obligations := List.mem_flatMap.mpr
    ⟨l,List.mem_filter.mpr ⟨hl,decide_eq_true live⟩,List.mem_map.mpr
      ⟨h,(line_cells _ hl).2.mem_erase_iff.mpr ⟨ne,contains⟩,rfl⟩⟩
  rw [put_on]
  apply all _ request ds s.distinct n s.center
  · intro i hi mem
    change i ∈ h :: marks at mem
    exact (List.mem_cons.mp mem).elim (fun e => gap.1.1 (e ▸ hi)) (s.apart i hi)
  · intro i hi
    obtain ⟨no,m⟩ := (line_cells _ hl).2.mem_erase_iff.mp hi
    exact (fill _ m).resolve_left no

theorem main (blocks : Urgent) (quiet : Calm) : Main := by
  intro ds s n calm
  apply Safe.of_step s.clear
  right
  intro x free
  have no := calm x free
  rw [put_on] at no ⊢
  refine ⟨no,?_⟩
  have start := CenterTriangle.extend s free no
  have size : (x :: ds).length = 6 := by simp [n]
  by_cases urgent : ∃ h, Gap (On (x :: ds)) goal h
  · obtain ⟨h,g⟩ := urgent
    exact .inr ⟨h,g.1,blocks _ start size h g⟩
  exact quiet _ start size (fun p fp wp => urgent ⟨p,fp,wp⟩)

end Cube5.MainForced
#print axioms Cube5.MainForced.main
#print axioms Cube5.MainForced.urgent


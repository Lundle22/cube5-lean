import Cube5.CenterPushOnceNet
import Cube5.QuietCollect

namespace Cube5.Once
open Threat QuietPlans Delay

abbrev old := On guards
abbrev marks (ds : List Cell) := On (ds ++ [62])

private theorem shift {f g : Cell → Cell} (iso : LineAutomorphism f g)
    {x o : Marks} (h : Standing x o) : Standing (x ∘ f) (o ∘ f) := by
  refine ⟨fun a b => ∃ u v, Standing u v ∧ a = u ∘ f ∧ b = v ∘ f,⟨x,o,h,rfl,rfl⟩,?_⟩
  rintro _ _ ⟨u,v,k,rfl,rfl⟩
  refine ⟨fun w => k.step.1 ((iso.win u).mp w),?_⟩
  intro p fp
  obtain ⟨now,full | ⟨q,fq,next⟩⟩ := k.step.2 (f p) fp
  · rw [iso.put]
    exact ⟨fun w => now ((iso.win _).mp w),.inl (fun j hj => full (f j) hj)⟩
  rw [iso.put]
  refine ⟨fun w => now ((iso.win _).mp w),.inr ⟨g q,?_,_,_,next,rfl,?_⟩⟩
  · change Free (Put u (f p)) v (f (g q))
    rwa [iso.right]
  rw [iso.put,iso.right]

structure Plan where
  z : Cell
  f : Cell → Nat
  s : Nat
  w : Nat
  good : Valid z f s w

def Plan.pass (d : Plan) (v : View) (ds : List Cell) : Bool :=
  accepts d.f d.s d.w (ds.map v.f)

variable {ds : List Cell} {v : View} {c a b : Cell} {d : Plan}

private theorem restore (pass : d.pass v ds = true)
    (mid : v.f c = 12) (endX : v.f b = 18) :
    ∃ r, v.f r = d.z ∧ Free (Put (marks ds) b) (Put old c) r ∧
      Standing (Put (marks ds) b) (Put (Put old c) r) := by
  obtain ⟨g,iso⟩ := v.auto
  have inj : ∀ i j, v.f i = v.f j ↔ i = j := by
    intro i j
    exact ⟨fun h => by simpa only [iso.left] using congrArg g h,congrArg v.f⟩
  have own : On (ds.map v.f ++ [18,62]) ∘ v.f = Put (marks ds) b := by
    funext i
    apply propext
    have lifted : v.f i ∈ ds.map v.f ↔ i ∈ ds := by
      simp only [List.mem_map,inj,exists_eq_right]
    change v.f i ∈ ds.map v.f ++ [18,62] ↔ i = b ∨ i ∈ ds ++ [62]
    simp only [List.mem_append,lifted,List.mem_cons,List.not_mem_nil,or_false]
    have e₁ : v.f i = 18 ↔ i = b := by rw [← endX, inj]
    have e₂ : v.f i = 62 ↔ i = 62 := by simpa only [v.center] using inj i 62
    rw [e₁,e₂]
    exact or_left_comm
  have their : On [12,0,24,33,91,104] ∘ v.f = Put old c := by
    funext i
    apply propext
    change v.f i ∈ 12 :: guards ↔ i = c ∨ i ∈ guards
    rw [List.mem_cons,← mid,inj,v.fixed]
  obtain ⟨fresh,h⟩ := d.good _ pass
  refine ⟨g d.z,iso.right _,?_,?_⟩
  · rw [← own,← their]
    change Free (On (ds.map v.f ++ [18,62])) (On [12,0,24,33,91,104]) (v.f (g d.z))
    rwa [iso.right]
  · rw [← own,← their,iso.put,iso.right]
    have eq : Put (On [12,0,24,33,91,104]) d.z = On [d.z,12,0,24,33,91,104] := by
      funext i; apply propext; exact List.mem_cons.symm
    rw [eq]
    exact shift iso h

private theorem primary (pass : d.pass v ds = true)
    (mid : v.f c = 12) (endX : v.f b = 18) (endO : v.f a = d.z) :
    Standing (Put (marks ds) b) (Put (Put old c) a) := by
  obtain ⟨r,eq,_,proof⟩ := restore pass mid endX
  obtain ⟨g,iso⟩ := v.auto
  have id : r = a := by simpa only [iso.left] using congrArg g (eq.trans endO.symm)
  rwa [← id]

private theorem fallback (pass : d.pass v ds = true)
    (mid : v.f c = 12) (endX : v.f a = 18) :
    ¬ Win (Put (marks ds) a) ∧ Answer (Put (marks ds) a) (Put old c) := by
  obtain ⟨r,_,fr,proof⟩ := restore pass mid endX
  exact ⟨proof.step.1,.inr ⟨r,fr,proof.safe⟩⟩


def three : List Cell → Bool
  | i :: j :: k :: _ => i != j && j != k && i != k
  | _ => false

private theorem outside {xs : List Cell} (clear : three xs = true) (p q : Cell) :
    ∃ i ∈ xs, i ≠ p ∧ i ≠ q := by
  match xs with
  | [] | [_] | [_,_] => simp [three] at clear
  | i :: j :: k :: t =>
    simp only [three,Bool.and_eq_true,bne_iff_ne] at clear
    by_cases h : i ≠ p ∧ i ≠ q
    · exact ⟨i,by simp,h⟩
    by_cases z : j ≠ p ∧ j ≠ q
    · exact ⟨j,by simp,z⟩
    exact ⟨k,by simp,by grind⟩

def calm (ds : List Cell) (c : Cell) : Bool :=
  lines.all fun l => l.any (c :: guards).contains ||
    three (l.filter fun i => !((62 :: ds).contains i))

private theorem unhurried (apart : ∀ i, marks ds i → ¬ Put old c i)
    (test : calm ds c = true) :
    Unhurried (marks ds) (Put old c) a b := by
  intro p fp _ _ q fq win
  obtain ⟨l,hl,fill⟩ := win
  have ok := Bool.or_eq_true_iff.mp (List.all_eq_true.mp test l hl)
  rcases ok with hit | hit
  · obtain ⟨i,hi,h⟩ := List.any_eq_true.mp hit
    have h' := List.mem_cons.mp (List.contains_iff_mem.mp h)
    rcases fill i hi with rfl|rfl|take
    · exact fq.2 (.inr h')
    · exact fp.2 h'
    · exact apart i take h'
  · obtain ⟨i,hi,ip,iq⟩ := outside hit p q
    obtain ⟨il,n⟩ := List.mem_filter.mp hi
    have taken : marks ds i := ((fill i il).resolve_left iq).resolve_left ip
    have has : i ∈ 62 :: ds := by
      change i ∈ ds ++ [62] at taken
      simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at *
      exact Or.symm taken
    simp [has] at n


def Aim (ds : List Cell) (c a b : Cell) (v u : View) : Prop :=
  v.f c = 12 ∧ v.f a = 6 ∧ v.f b = 18 ∧
  u.f c = 12 ∧ u.f a = 18 ∧ u.f b = 6 ∧
  c ∉ ds ++ [62] ∧ a ∉ ds ++ [62] ∧ b ∉ ds ++ [62] ∧
  c ∉ guards ∧ a ∉ c :: guards ∧ b ∉ c :: guards ∧ a ≠ b

instance (ds : List Cell) (c a b : Cell) (v u : View) : Decidable (Aim ds c a b v u) := by
  unfold Aim; infer_instance

private theorem canonical : Win (Put (Put (Put old 12) 6) 18) := by
  refine ⟨[0,6,12,18,24],by decide +kernel,?_⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> simp [Put,old,On,guards]

private theorem aimWin (mid : v.f c = 12) (left : v.f a = 6) (right : v.f b = 18) :
    Win (Put (Put (Put old c) a) b) := by
  obtain ⟨g,iso⟩ := v.auto
  have base : old ∘ v.f = old := funext (fun i => propext (v.fixed i))
  have h := (iso.win _).mpr canonical
  rw [← right,← left,← mid,← iso.put,← iso.put,← iso.put,base] at h
  exact h

def Test (ds : List Cell) (c a b : Cell) (v u : View) (p q : Plan) : Prop :=
  Aim ds c a b v u ∧ p.z = 6 ∧ p.pass v ds = true ∧ q.pass u ds = true ∧
  (q.z = 6 ∨ ((∀ i ∈ ds ++ [62], i ∉ c :: guards) ∧ calm ds c = true))

instance (ds : List Cell) (c a b : Cell) (v u : View) (p q : Plan) :
    Decidable (Test ds c a b v u p q) := by
  unfold Test; infer_instance

theorem answer (ds : List Cell) (c a b : Cell) (v u : View) (p q : Plan)
    (ok : Test ds c a b v u p q) :
    Answer (On (ds ++ [62])) (On [0,24,33,91,104]) := by
  obtain ⟨aim,primaryZ,first,other,mode⟩ := ok
  obtain ⟨mid,left,right,mid',right',left',cx,ax,bx,co,ao,bo,ne⟩ := aim
  have fa : Free (marks ds) (Put old c) a :=
    ⟨ax,fun t => ao (List.mem_cons.mpr t)⟩
  have fb : Free (marks ds) (Put old c) b :=
    ⟨bx,fun t => bo (List.mem_cons.mpr t)⟩
  have win := aimWin mid left right
  have save := primary first mid right (left.trans primaryZ.symm)
  refine .inr ⟨c,⟨cx,co⟩,?_⟩
  rcases mode with same|⟨apart,quiet⟩
  · exact both_sides fa fb ne win save (primary other mid' right' (left'.trans same.symm))
  · have clear : ∀ i, marks ds i → ¬ Put old c i :=
      fun i hi t => apart i hi (List.mem_cons.mpr t)
    exact one_sided fa fb ne win (unhurried clear quiet) save (fallback other mid' right')

end Cube5.Once

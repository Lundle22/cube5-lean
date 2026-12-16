import Cube5.QuietSchedule
import Cube5.MainForcedCore

namespace Cube5.QuietPlans
open NetStamp Delay Book CenterTriangle
set_option maxHeartbeats 2600000

def color (i : Cell) := bit 34780804802269728051477198164176163422 i.val
def level (i : Cell) := Nat.land (Nat.shiftRight 19757747043908650771546797331753337329585337566674056802690057258378067339114291077486211153919816041733847345333896184751556049847128361931134922936256773517473622838357999026289929350636468828129562199527659234200696418491954493609814340018630219879450119521535 (Nat.mul 7 i.val)) 127
def first (i : Cell) := Nat.land (Nat.shiftRight 40061354111068191122869261884739453854738789473963064622940264196526154292692884517232025061654022658869451111637127064127492981311173369005389833736960721511385844861495011835189308304781221121830884912690593877799393253197691940571219041474929389280758645948544 (Nat.mul 7 i.val)) 127

def Extra (i : Cell) := i ∉ 62 :: guards

instance (i : Cell) : Decidable (Extra i) := by unfold Extra; infer_instance

def Eligible (as : List Cell) (i : Cell) : Prop :=
  Extra i ∧ i ∉ as ∧ ∀ x ∈ as, color i = color x → level x ≤ level i

instance (as : List Cell) (i : Cell) : Decidable (Eligible as i) := by
  unfold Eligible; infer_instance

def Holds (xs : List Cell) : Prop := Quiet (On (xs ++ [62])) goal → Answer (On (xs ++ [62])) goal

def Covers (as : List Cell) : Prop :=
  ∀ r u, Eligible as r → Eligible as u → r ≠ u → Holds (u :: r :: as)

def Mono (as : List Cell) : Prop :=
  as.Nodup ∧ (∀ x ∈ as, Extra x) ∧ (∀ x ∈ as, ∀ y ∈ as, color x = color y)

def AllTriples : Prop := ∀ a b c, Mono [a,b,c] → Covers [a,b,c]

theorem switch {xs ys : List Cell} (e : ∀ i, i ∈ xs ↔ i ∈ ys) (h : Holds xs) : Holds ys := by
  have eq : On (xs ++ [62]) = On (ys ++ [62]) := by
    funext i; apply propext
    simp only [On,List.mem_append,e i]
  unfold Holds at *
  rwa [← eq]

theorem exchange {xs ys : List Cell} (e : ∀ i, i ∈ xs ↔ i ∈ ys) (h : Covers xs) :
    Covers ys := by
  have same (i : Cell) (v : Eligible ys i) : Eligible xs i :=
    ⟨v.1,fun w => v.2.1 ((e i).mp w),fun x m => v.2.2 x ((e x).mp m)⟩
  intro r u p q n
  exact switch (fun i => by simp only [List.mem_cons,e i]) (h r u (same r p) (same u q) n)

private theorem select (ds : List Cell) (size : ds.length = 5) :
    ∃ a b c r u, List.Perm [a,b,c,r,u] ds ∧
      (∀ x ∈ [a,b,c], ∀ y ∈ [a,b,c], color x = color y) ∧
      ∀ i ∈ [r,u], ∀ x ∈ [a,b,c], color i = color x → level x ≤ level i := by
  have many : ∃ e : Bool, 3 ≤ (ds.filter (fun i => color i == e)).length := by
    have len := (List.filter_append_perm color ds).length_eq
    rw [List.length_append] at len
    by_cases h : 3 ≤ (ds.filter color).length
    · exact ⟨true,by simpa using h⟩
    exact ⟨false,by simpa using (show 3 ≤ (ds.filter (fun i => !color i)).length by omega)⟩
  obtain ⟨e,more⟩ := many
  let p := fun i => color i == e
  let le := fun x y => decide (level x ≤ level y)
  let others := ds.filter (fun i => !p i)
  have perm := List.mergeSort_perm (ds.filter p) le
  have mono := List.sorted_mergeSort (le := le)
    (by intro i j k; simp [le]; omega) (by intro i j; simp [le]; omega) (ds.filter p)
  have len : 3 ≤ ((ds.filter p).mergeSort le).length := perm.length_eq.symm ▸ more
  have shape : ∀ l : List Cell, 3 ≤ l.length → ∃ a b c tail, l = a::b::c::tail := by
    rintro (_ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩) h <;> simp_all only [List.length_nil,List.length_cons]
    all_goals first | omega | exact ⟨a,b,c,tail,rfl⟩
  obtain ⟨a,b,c,tail,eq⟩ := shape _ len
  rw [eq] at perm mono
  have all : List.Perm (a :: b :: c :: (tail ++ others)) ds :=
    (perm.append_right others).trans (List.filter_append_perm p ds)
  have two : (tail ++ others).length = 2 := by
    have h := all.length_eq
    simp only [List.length_cons] at h
    omega
  have pair : ∀ l : List Cell, l.length = 2 → ∃ r u, l = [r,u] := by
    rintro (_ | ⟨r,_ | ⟨u,_ | ⟨i,rest⟩⟩⟩) h <;> simp at h
    exact ⟨r,u,rfl⟩
  obtain ⟨r,u,eu⟩ := pair _ two
  rw [eu] at all
  have same (x : Cell) (m : x ∈ [a,b,c]) : color x = e := by
    have mem : x ∈ a :: b :: c :: tail := by simp at m ⊢; grind
    exact beq_iff_eq.mp (List.mem_filter.mp (perm.mem_iff.mp mem)).2
  refine ⟨a,b,c,r,u,all,fun x hx y hy => (same x hx).trans (same y hy).symm,?_⟩
  intro i hi x hx ei
  rw [← eu,List.mem_append] at hi
  rcases hi with t|other
  · simp only [List.pairwise_cons,le,decide_eq_true_eq] at mono
    simp at hx
    rcases hx with rfl|rfl|rfl
    · exact mono.1 i (by simp [t])
    · exact mono.2.1 i (by simp [t])
    exact mono.2.2.1 i t
  have bad := (List.mem_filter.mp other).2
  simp [p,ei,same x hx] at bad

theorem calm (all : AllTriples) : MainForced.Calm := by
  intro xs h n quiet
  have perm := List.perm_cons_erase h.center
  have len : (xs.erase 62).length = 5 := by
    have l := perm.length_eq
    rw [List.length_cons] at l
    omega
  obtain ⟨a,b,c,r,u,k,same,ok⟩ := select _ len
  have back := (k.cons 62).trans perm.symm
  have nd := back.nodup_iff.mpr h.distinct
  have extra (i) (m : i ∈ [a,b,c,r,u]) : Extra i := by
    have ne : i ≠ 62 := fun e => (List.nodup_cons.mp nd).1 (e ▸ m)
    exact fun v => (List.mem_cons.mp v).elim ne (h.apart _ (back.mem_iff.mp (List.mem_cons_of_mem _ m)))
  have diff : [a,b,c].Nodup ∧ r ∉ [a,b,c] ∧ u ∉ [a,b,c] ∧ r ≠ u := by
    simp at nd ⊢
    grind
  have work := all a b c ⟨diff.1,fun i t => extra i (by simp at t ⊢; grind),same⟩
  have finish := work r u ⟨extra _ (by simp),diff.2.1,ok r (by simp)⟩
    ⟨extra _ (by simp),diff.2.2.1,ok u (by simp)⟩ diff.2.2.2
  have eq : On ([u,r,a,b,c] ++ [62]) = On xs := by
    funext i; apply propext
    change i ∈ [u,r,a,b,c,62] ↔ i ∈ xs
    rw [← back.mem_iff]; simp only [List.mem_cons,List.not_mem_nil,or_comm,or_assoc,or_left_comm]
  unfold Holds at finish
  rw [eq] at finish
  exact finish quiet

end Cube5.QuietPlans
#print axioms Cube5.QuietPlans.calm

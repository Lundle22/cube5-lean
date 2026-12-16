import Cube5.TriRow6
import Cube5.TriRow7
import Cube5.Orbit

namespace Cube5.Defenses
open Orbit

theorem shortRows : ∀ r ∈ Next.left, Next.Holds r := by
  have cases : ∀ r ∈ Next.left, r = (52,[57,67]) ∨ r = (57,[52,67]) := by decide +kernel
  intro r hit
  rcases cases r hit with rfl | rfl
  · refine ⟨fun _ => ?_,fun bad => by contradiction⟩
    change Safe (On [62,64,72,57,67]) (Put MainFour 52)
    rw [show Put MainFour 52 = On [0,91,83,100,52] by
      funext p; simp [Put, MainFour, On, or_assoc, or_left_comm, or_comm]]
    exact TriGrid.row6
  · refine ⟨fun _ => ?_,fun bad => by contradiction⟩
    change Safe (On [62,64,72,52,67]) (Put MainFour 57)
    rw [show Put MainFour 57 = On [0,91,83,100,57] by
      funext p; simp [Put, MainFour, On, or_assoc, or_left_comm, or_comm]]
    exact TriGrid.row7

/-- The whole delayed-block list is discharged without assuming Hinge.Plan. -/
theorem delayed : Twin.Delayed := Next.complete_delayed shortRows

theorem allRows : Twin.rows.Nodup ∧ Twin.rows.length = 24 ∧
    ∀ r ∈ Twin.rows, Next.Holds r :=
  ⟨Next.accounting.1,by decide +kernel,delayed⟩

def Both : Prop := ∀ xs, twins xs → Minimum twins MainFour xs → Twin.Defend (On xs) MainFour

theorem bothOfRepresentatives (plan : Both) : Twin := by
  apply twins_of_cases _ delayed
  intro xs s has64 has72 size quiet
  have ok : twins xs := ⟨s,has64,has72,size,quiet⟩
  clear s has64 has72 size quiet
  induction xs using WellFounded.induction (measure rank).wf with
  | h xs smaller =>
    by_cases minimal : Minimum twins MainFour xs
    · exact plan xs ok minimal
    apply Classical.byContradiction
    intro bad
    apply minimal
    intro ys member f g sym same relabel
    apply Nat.le_of_not_gt
    intro strict
    have ans : Twin.Defend (On ys) MainFour := smaller ys strict member
    have result := transfer ans sym
    rw [same, relabel] at result
    exact bad result

end Cube5.Defenses

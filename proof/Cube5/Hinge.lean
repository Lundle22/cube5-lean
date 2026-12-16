import Cube5.TwinPool
import Cube5.Remaining

namespace Cube5.Hinge

open Twin AxisNext Delay

def core : Marks := On [62,64,72,57]

/-- The list consists of all choices outside the last two free cells of the line.
    None of these moves can win or create an immediate winning point. -/
def options : List Cell :=
  (List.finRange 125).filter fun i => ![62,64,72,57,0,91,83,100,52,67].contains i

theorem count : options.length = 115 ∧ options.Nodup := by decide +kernel

def Plan : Prop :=
  ∀ z ∈ options, ∃ v, v ≠ 52 ∧ v ≠ 67 ∧
    Free (Put core z) MainFour v ∧ Safe (Put core z) (Put MainFour v)

private theorem far {p q : Cell} (pq : (p = 52 ∧ q = 67) ∨ (p = 67 ∧ q = 52))
    {z : Cell} (fr : Free (Put core p) (Put MainFour q) z) : z ∈ options := by
  refine List.mem_filter.mpr ⟨in_board z, ?_⟩
  rcases pq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [core, MainFour, On, Put, Free, or_left_comm, or_comm, or_assoc] at fr ⊢ <;>
    simp only [and_assoc, and_comm, and_left_comm] at fr ⊢ <;> exact fr

private theorem counter : ∀ l ∈ lines, ∃ u ∈ l, ∃ v ∈ l, ∃ w ∈ l,
    u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬ MainFour u ∧ ¬ MainFour v ∧ ¬ MainFour w := by
  unfold MainFour On
  decide +kernel

private theorem noWin (v w : Cell) : ¬ Win (Put (Put MainFour v) w) := by
  rintro ⟨l, hl, full⟩
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,na,nb,nc⟩ := counter l hl
  have two (i : Cell) (hi : i ∈ l) (notO : ¬ MainFour i) : i = w ∨ i = v :=
    (full i hi).imp_right (fun h => h.resolve_right notO)
  rcases two a ha na with h | h <;> rcases two b hb nb with j | j <;>
    rcases two c hc nc with k | k <;>
    first | exact ab (h.trans j.symm) | exact ac (h.trans k.symm) | exact bc (j.trans k.symm)

theorem delayed (plan : Plan) {p q : Cell}
    (pair : (p = 52 ∧ q = 67) ∨ (p = 67 ∧ q = 52)) :
    Safe (Put core p) (Put MainFour q) := by
  have gap : Gap (Put core p) MainFour q := by
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      unfold Gap Free Win Put core MainFour On <;> decide +kernel
  have clear : ¬ Win (Put core p) := by
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      unfold Win Put core On <;> decide +kernel
  apply Safe.of_step clear
  right
  intro z free
  obtain ⟨v, n52, n67, legal, future⟩ := plan z (far pair free)
  have vp : v ≠ p := by rcases pair with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
  have vq : v ≠ q := by rcases pair with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> assumption
  have legalP : Free (Put core z) (Put MainFour v) p :=
    ⟨fun h => h.elim (fun e => free.1 (.inl e.symm)) (by
        rcases pair with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> unfold core On <;> decide),
      fun h => h.elim (Ne.symm vp) (by
        rcases pair with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> unfold MainFour On <;> decide)⟩
  have answer := (future.step
    (fun win => noWin v v (win_mono (fun _ old => .inr old) win)) legalP).2
  have swap : Put (Put core z) p = Put (Put core p) z :=
    funext fun _ => propext or_left_comm
  rw [swap] at answer
  have now : Gap (Put (Put core p) z) (Put MainFour v) q :=
    ⟨⟨fun hit => hit.elim (fun e => free.2 (.inl e.symm)) gap.1.1,
      fun hit => hit.elim (Ne.symm vq) gap.1.2⟩,
      win_mono (fun _ hit => hit.imp_right (fun old => .inr old)) gap.2⟩
  have defend := forced now (fun w _ => noWin v w) answer
  have turn : Put (Put MainFour v) q = Put (Put MainFour q) v :=
    funext fun _ => propext or_left_comm
  rw [turn] at defend
  refine ⟨defend.noWin, .inr ⟨v, ⟨?_, fun hit => hit.elim vq legal.2⟩, defend⟩⟩
  rw [← swap]
  exact fun hit => hit.elim vp legal.1

theorem first (plan : Plan) :
    Safe (On [62,64,72,57,67]) (Put MainFour 52) := by
  have d := delayed (p := 67) (q := 52) plan (.inr ⟨rfl,rfl⟩)
  rw [show Put core 67 = On [62,64,72,57,67] by
    funext i; simp [Put, core, On, or_comm, or_left_comm, or_assoc]] at d
  exact d

theorem second (plan : Plan) :
    Safe (On [62,64,72,52,67]) (Put MainFour 57) := by
  have d := delayed (p := 52) (q := 67) plan (.inl ⟨rfl,rfl⟩)
  have m : reflect ∈ moves := by simp [moves]
  obtain ⟨⟨g,sym⟩, keep, _⟩ := stable m
  have left : Put core 52 ∘ reflect = On [62,64,72,52,67] := by
    funext i
    apply propext
    have check : ∀ j ∈ List.finRange 125,
        Put core 52 (reflect j) ↔ On [62,64,72,52,67] j := by
      unfold core Put On
      decide +kernel
    exact check i (in_board i)
  have right : Put MainFour 67 ∘ reflect = Put MainFour 57 := by
    calc
      _ = Put MainFour (reflect 57) ∘ reflect := by rw [show reflect 57 = 67 by decide +kernel]
      _ = Put (MainFour ∘ reflect) 57 := (sym.put MainFour 57).symm
      _ = _ := by rw [keep]
  have mapped := d.relabel sym
  rwa [left, right] at mapped

end Cube5.Hinge

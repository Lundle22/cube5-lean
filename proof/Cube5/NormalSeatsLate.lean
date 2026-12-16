import Cube5.NormalSeatsNext
namespace Cube5.NormalSeats
open Delay Network NetStamp CenterPushN Book

abbrev Later (q : Cell) (us : List Cell) :=
  Answer (On (us ++ [91,62])) (On (q :: pieces))

theorem late {q z : Cell} {xs : List Cell} {m : Nat}
    (report : Single.Report (xs ++ [91,62]) (z :: q :: pieces) m)
    (test : z ∉ xs ++ [91,62] ∧ z ∉ q :: pieces ∧
      (xs ++ [91,62]).length + (z :: q :: pieces).length < 124 ∧
      m ||| lineMask (xs ++ [91,62]) ||| lineMask (z :: q :: pieces) = 2^125-1) :
    Later q xs := by
  unfold Later
  refine .inr ⟨z,⟨test.1,test.2.1⟩,?_⟩
  rw [put_on]
  exact Single.safe report test.2.2.1 test.2.2.2

private theorem againLate {k : Nat} (iso : Good k) (q x y p u : Cell)
    (save : Answer (On [move k x,move k y,move k p,move k u,91,62]) (On (move k q :: pieces))) :
    Answer (On [u,x,y,p,91,62]) (On (q :: pieces)) := by
  obtain ⟨⟨g,aut⟩,a,b,c⟩ := iso
  have same (v z : Cell) : move k v = move k z ↔ v = z :=
    ⟨fun e => by simpa only [aut.left] using congrArg g e,fun e => congrArg _ e⟩
  have xeq : On [move k x,move k y,move k p,move k u,91,62] ∘ move k =
      On [u,x,y,p,91,62] := by
    funext i
    change (move k i ∈ [move k x,move k y,move k p,move k u,91,62]) = (i ∈ [u,x,y,p,91,62])
    have center : move k i = 62 ↔ i = 62 := by simpa only [b] using same i 62
    have extra : move k i = 91 ↔ i = 91 := by simpa only [a] using same i 91
    simp only [List.mem_cons,List.not_mem_nil,or_false,same,center,extra,or_left_comm,or_comm,or_assoc]
  have yeq : On (move k q :: pieces) ∘ move k = On (q :: pieces) := by
    funext i
    change (move k i ∈ move k q :: pieces) = (i ∈ q :: pieces)
    have direct : (move k i ∈ pieces) = (i ∈ pieces) := congrFun c i
    simp only [List.mem_cons,same,direct]
  have w := equiv aut save
  rwa [xeq,yeq] at w

theorem patch {t : Cell} {xs : List Cell} {k : Nat}
    (save : Later t xs) (iso : Good k) (q x y p u : Cell)
    (test : move k q = t ∧ xs ⊆ [move k x,move k y,move k p,move k u] ∧
        [move k x,move k y,move k p,move k u] ⊆ xs) :
    Row q x y p (2^u.val) := by
  intro v hit
  change (2^u.val).testBit v.val = true at hit
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at hit
  have h : u = v := Fin.ext hit
  subst v
  apply againLate iso
  have eq : On [move k x,move k y,move k p,move k u,91,62] = On (xs ++ [91,62]) := by
    funext i
    change (i ∈ [move k x,move k y,move k p,move k u] ++ [91,62]) = (i ∈ xs ++ [91,62])
    rw [List.mem_append,List.mem_append]
    exact propext (or_congr ⟨fun h => test.2.2 h,fun h => test.2.1 h⟩ Iff.rfl)
  rw [eq,test.1]
  exact save

end Cube5.NormalSeats
#print axioms Cube5.NormalSeats.patch
#print axioms Cube5.NormalSeats.late


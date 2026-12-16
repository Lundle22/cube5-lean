import Cube5.NormalSeatsSym
import Cube5.NormalSeatsBank
namespace Cube5.NormalSeats
open Delay Packed Network NetStamp CenterPushN Book

abbrev Row (q x y p : Cell) (m : Nat) :=
  Single.Report [x,y,p,91,62] (q :: pieces) m

private theorem again {k : Nat} (iso : Good k) (q x y p u : Cell)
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

theorem useRow {k s : Nat} {f : Cell → Nat} {t : Cell}
    (plan : Valid (t :: pieces) f s) (iso : Good k)
    (q x y p : Cell) (us : List Cell)
    (test : move k q = t ∧ us.all (fun u => accepts f s [move k x,move k y,move k p,move k u]) = true) :
    Row q x y p (lineMask us) := by
  intro u hit
  obtain ⟨rfl,ok⟩ := test
  exact again iso _ _ _ _ _ (plan _ (List.all_eq_true.mp ok u ((lineMask_spec _ _).mp hit)))

theorem endRow {q x y p : Cell} {m : Nat} (done : Row q x y p m)
    (test : q ∉ [x,y,p,91,62,33,104,24,0] ∧
      m ||| lineMask [x,y,p,91,62] ||| lineMask (q :: pieces) = 2^125-1) :
    Full y p x := by
  refine .inr ⟨q,?_,?_⟩
  · have free := test.1
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simp [Free,On,base,pieces,free]
  unfold base
  rw [put_on]
  exact Single.safe done (by simp [pieces]) test.2

theorem recover {i j r : Cell} {k : Nat} (ok : Full i j r) (iso : Good k)
    (x y p : Cell) (test : [move k x,move k y,move k p].Nodup ∧
      [move k x,move k y,move k p] ⊆ [i,j,r] ∧ [i,j,r] ⊆ [move k x,move k y,move k p]) :
    Secured x y (2^p.val) := by
  apply singleton
  apply reverse iso x y p
  have eq : On [move k p,move k x,move k y,91,62] = On [r,i,j,91,62] := by
    funext v
    have main : v ∈ [move k x,move k y,move k p] ↔ v ∈ [i,j,r] :=
      ⟨fun h => test.2.1 h,fun h => test.2.2 h⟩
    simp only [On,List.mem_cons,List.not_mem_nil,or_false] at main ⊢
    rw [show (v = move k p ∨ v = move k x ∨ v = move k y ∨ v = 91 ∨ v = 62) =
        ((v = move k x ∨ v = move k y ∨ v = move k p) ∨ v = 91 ∨ v = 62) by
          simp [or_left_comm,or_assoc,or_comm],main]
    simp [or_left_comm,or_assoc,or_comm]
  unfold Full
  rw [eq]
  exact ok

end Cube5.NormalSeats
#print axioms Cube5.NormalSeats.endRow
#print axioms Cube5.NormalSeats.recover


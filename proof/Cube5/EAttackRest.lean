import Cube5.EAttackRestCore
import Cube5.EAttackTwenty
import Cube5.EAttackMinorM
import Cube5.EAttackMinorN

namespace Cube5.EAttack
open CenterTriangle.Sharp CenterTriangle.Sharp.Seat Delay

/-- Reorder the three attack cells so the extra one is played after
    the two marks from a certified five-against-five position. -/
private theorem fromPair {xs : List Cell} {q a b : Cell}
    (len : xs.length = 3) (nd : (xs ++ base).Nodup)
    (apart : ∀ i ∈ xs ++ base, i ∉ q :: before)
    (ma : a ∈ xs) (mb : b ∈ xs) (diff : a ≠ b)
    (no : ¬ Win (On (q :: before)))
    (safe : Safe (On (a :: b :: base)) (On (q :: before))) :
    Answer (On (xs ++ base)) (On (q :: before)) := by
  obtain ⟨unique,_,sep⟩ := List.pairwise_append.mp nd
  obtain ⟨p,mp,out⟩ : ∃ p ∈ xs, p ∉ [a,b] := by
    apply Classical.byContradiction
    intro short
    have le := cover_length (xs := [a,b]) unique
      (fun p hp => Classical.byContradiction (fun e => short ⟨p,hp,e⟩))
    rw [len] at le
    contradiction
  have fresh : p ∉ base := fun e => sep p mp p e rfl
  have legal : Free (On (a :: b :: base)) (On (q :: before)) p := by
    refine ⟨?_,apart p (List.mem_append_left base mp)⟩
    simpa [On,not_or,and_assoc] using And.intro out fresh
  have align : On ([p,a,b] ++ base) = On (xs ++ base) := by
    have sub : [p,a,b] ⊆ xs := by
      intro i hi
      simp at hi
      rcases hi with rfl | rfl | rfl <;> assumption
    have eq := sameMarks (List.nodup_cons.mpr ⟨out,by simp [diff]⟩) len.symm sub
    funext i
    apply propext
    simp only [On,List.mem_append]
    exact or_congr (Iff.of_eq (congrFun eq i)) Iff.rfl
  rw [← align]
  have ans := (safe.step no legal).2
  rw [put_on] at ans
  exact ans

theorem reduce (rest : Rest) : QuietPlan := by
  intro q ok xs len nd apart inc calm
  have no : ¬ Win (On (q :: before)) := by
    have all : ∀ v ∈ choices, ¬ Win (On (v :: before)) := by
      unfold Win On
      decide +kernel
    exact all q ok
  by_cases first : q = 20
  · subst q
    exact fromPair len nd apart (inc.2.1 (by decide)) (inc.2.2 rfl) (by decide) no twenty
  by_cases second : q = 83 ∧ 112 ∈ xs
  · obtain ⟨rfl,in112⟩ := second
    exact fromPair len nd apart (inc.2.1 (by decide)) in112 (by decide) no minorM
  by_cases third : q = 41 ∧ 112 ∈ xs ∧ 124 ∈ xs
  · obtain ⟨rfl,in112,in124⟩ := third
    exact fromPair len nd apart in112 in124 (by decide) no minorN
  exact rest q ok xs len nd apart inc calm first
    (fun e m => second ⟨e,m⟩) (fun e m n => third ⟨e,m,n⟩)

end Cube5.EAttack

#print axioms Cube5.EAttack.twenty
#print axioms Cube5.EAttack.minorM
#print axioms Cube5.EAttack.minorN
#print axioms Cube5.EAttack.reduce

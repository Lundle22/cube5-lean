import Cube5.CenterPush
import Cube5.CenterPushFace
import Cube5.CenterPushCorner

namespace Cube5.Triangle
open CenterPush Network

/-- A private endpoint may move to any point of the same line in the
    pool. A wiring gives a sufficient test but need not be used here. -/
def Along (t : Table) (pool : List Cell) (p q : Cell) : Prop :=
  q ∈ pool ∧ ∀ l ∈ lines, p ∈ l → t.left p ∈ l → q ∈ l

def Fits (t : Table) (slots roots ds : List Cell) : Prop :=
  ds ⊆ slots ++ roots ∧ ∃ f : Cell → Cell,
    (∀ i ∈ slots, Along t (slots ++ roots) i (f i) ∧ f i ∉ ds) ∧
    ∀ i ∈ slots, ∀ j ∈ slots, f i = f j → i = j

theorem direct {t : Table} {slots roots os ds : List Cell} {g : Wiring} {z : Cell}
    (ok : verify t [62] os z g slots roots = true)
    (fit : Fits t slots roots ds) : Safe (On (62 :: ds)) (On (z :: os)) := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨test,_⟩,_⟩,_,members,privateSlot,_⟩ := ok
  have room : Flexible t (On [62]) (On (z :: os)) slots (slots ++ roots)
      (Along t (slots ++ roots)) := by
    refine ⟨?_,fun i h => ⟨List.mem_append_left _ h,privateSlot _ h⟩,
      fun l hl _ hi _ hit _ edge => edge.2 _ hl hi hit,fun _ _ _ edge => edge.1⟩
    intro i hi
    obtain ⟨a,b,c,d⟩ := members i hi
    exact ⟨⟨a,b⟩,c,d⟩
  obtain ⟨inc,f,move,inj⟩ := fit
  have safe := flexible_safe test room (On ds) (fun _ hi => inc hi)
    ⟨f,fun i hi => ⟨(move i hi).1.1,move i hi⟩,inj⟩
  have eq : (fun i => On [62] i ∨ On ds i) = On (62 :: ds) := by
    funext i
    exact propext (by simp [On])
  rwa [eq] at safe

theorem fitting {t : Table} {slots roots os xs : List Cell} {g : Wiring} {z : Cell}
    (ok : verify t [62] os z g slots roots = true)
    (center : 62 ∈ xs) (fit : Fits t slots roots (xs.erase 62)) :
    Safe (On xs) (On (z :: os)) := by
  have eq : On (62 :: xs.erase 62) = On xs := by
    funext i
    exact propext (List.perm_cons_erase center).symm.mem_iff
  have safe := direct ok fit
  rwa [eq] at safe

def Outside (r : Rule) (a b c : Cell) (t : Table) (slots roots : List Cell) : Prop :=
  ∀ xs, CenterSet (board a b c) xs → xs.length = 8 →
    r.use 8 (On xs) (board a b c) → ¬ Fits t slots roots (xs.erase 62) →
    Safe (On xs) (board a b c)

abbrev FaceRemaining (r : Rule) := Outside r 12 41 56 Face.table Face.slots Face.roots
abbrev CornerRemaining (r : Rule) := Outside r 20 37 106 Corner.table Corner.slots Corner.roots

theorem face_done {r : Rule} (jobs : FaceRemaining r) : Finish r 12 41 56 := by
  intro xs s n valid
  by_cases fits : Fits Face.table Face.slots Face.roots (xs.erase 62)
  · have saved := fitting Face.verified s.center fits
    have eq : board 12 41 56 = On [56,0,24,33,91,104,12,41] := by
      have proof : ∀ i : Cell, board 12 41 56 i ↔ On [56,0,24,33,91,104,12,41] i := by
        unfold board CenterTriangle.goal Put On
        decide +kernel
      exact funext fun i => propext (proof i)
    rwa [eq]
  exact jobs xs s n valid fits

theorem corner_done {r : Rule} (jobs : CornerRemaining r) : Finish r 20 37 106 := by
  intro xs s n valid
  by_cases fits : Fits Corner.table Corner.slots Corner.roots (xs.erase 62)
  · have saved := fitting Corner.verified s.center fits
    have eq : board 20 37 106 = On [106,0,24,33,91,104,20,37] := by
      have proof : ∀ i : Cell, board 20 37 106 i ↔ On [106,0,24,33,91,104,20,37] i := by
        unfold board CenterTriangle.goal Put On
        decide +kernel
      exact funext fun i => propext (proof i)
    rwa [eq]
  exact jobs xs s n valid fits

theorem remaining {r : Rule} (face : FaceRemaining r) (corner : CornerRemaining r)
    (faceFallback : Fallback r 12 41 56) (cornerFallback : Fallback r 20 37 106) :
    CenterTriangle.Main :=
  CenterPush.main (face_done face) (corner_done corner) faceFallback cornerFallback

end Cube5.Triangle

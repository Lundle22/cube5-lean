import Cube5.MixedShift

namespace Cube5.Mixed
open TriGrid MixedOpen

def Known (m n : Nat) (p q r : Cell) : Prop :=
  m.testBit (index p q r) = true ∨
  (r = 91 ∧ n.testBit (index p q 0) = true)

theorem answer {m n : Nat} (t : Table m) (backup : Extra n) {p q r : Cell}
    (ok : Eligible p q) (rp : r ≠ p) (rq : r ≠ q) (yes : Known m n p q r) :
    Delay.Answer (On [124,93,p,q,r]) (On [33,31,0,62]) := by
  have response : ∃ z, z ∉ [r,q,p,124,93] ∧ z ∉ [33,31,0,62] ∧
      Safe (On [r,q,p,124,93]) (On (z :: [33,31,0,62])) := by
    rcases yes with hit | ⟨rfl,go⟩
    · exact t p q r hit
    exact backup p q ok (Ne.symm rp) (Ne.symm rq) go
  obtain ⟨z,a,b,safe⟩ := response
  rw [show On [124,93,p,q,r] = On [r,q,p,124,93] by
      funext i; simp [On,or_assoc,or_comm,or_left_comm]]
  exact .inr ⟨z,⟨a,b⟩,by rw [put_on]; exact safe⟩

def Gaps (m n : Nat) (p q : Cell) : Prop :=
  ∀ r, r ∉ denied → r ≠ p → r ≠ q → ¬ Known m n p q r →
    Delay.Answer (On [124,93,p,q,r]) (On [33,31,0,62])

theorem supplement {m n : Nat} (t : Table m) (backup : Extra n) {p q : Cell}
    (ok : Eligible p q) (gaps : Gaps m n p q) :
    FamilyOpen.Flexible (On [124,93,p,q]) Outside.other := by
  have cover : Grid (fun i j => i = p ∧ j = q) := by
    rintro i j _ ⟨rfl,rfl⟩ r free rp rq
    by_cases yes : Known m n i j r
    · exact answer t backup ok rp rq yes
    exact gaps r free rp rq yes
  exact canonical cover ok ⟨rfl,rfl⟩

end Cube5.Mixed

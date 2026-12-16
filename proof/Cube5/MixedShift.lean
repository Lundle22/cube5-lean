import Cube5.MixedRules

namespace Cube5.Mixed
open TriGrid MixedOpen

def Extra (m : Nat) : Prop :=
  ∀ p q : Cell, Eligible p q → p ≠ 91 → q ≠ 91 → m.testBit (index p q 0) = true →
    ∃ z, z ∉ [91,q,p,124,93] ∧ z ∉ [33,31,0,62] ∧
      Safe (On [91,q,p,124,93]) (On (z :: [33,31,0,62]))

variable {m n : Nat}

theorem add (first : Extra m) (second : Extra n) : Extra (m ||| n) := by
  intro p q ok a b hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  exact hit.elim (first p q ok a b) (second p q ok a b)

theorem spot {p q : Cell}
    (reply : ∃ z, z ∉ [91,q,p,124,93] ∧ z ∉ [33,31,0,62] ∧
      Safe (On [91,q,p,124,93]) (On (z :: [33,31,0,62]))) : Extra (oneBit p q 0) := by
  intro i j _ _ _ bit
  rw [oneBit,Nat.testBit_two_pow,decide_eq_true_eq] at bit
  unfold index at bit
  have hp : i = p := Fin.ext (by omega)
  have hq : j = q := Fin.ext (by omega)
  rwa [hp,hq]

/-- After the exceptional X5 move, O5 may have to avoid two previously
    played cells. Remove both slices even if a certificate contained them. -/
def project (v : Cell) (a : Nat) : Nat :=
  let rows := finished (v :: 91 :: denied) a
  rows ^^^ (rows &&& (A [v] ||| B [v]))

theorem later {v : Cell} (free : v ∉ [91,124,93,33,31,0,62])
    (t : Book [91,124,93] (v :: [33,31,0,62]) m) : Extra (project v m) := by
  intro p q ok _ _ bit
  have pick (a b i : Nat) (u : (a ^^^ (a &&& b)).testBit i = true) :
      a.testBit i = true ∧ b.testBit i ≠ true := by
    rw [Nat.testBit_xor,Nat.testBit_and] at u
    revert u
    generalize a.testBit i = aa
    generalize b.testBit i = bb
    cases aa <;> cases bb <;> decide
  have has := pick (finished (v :: 91 :: denied) m) (A [v] ||| B [v]) (index p q 0) bit
  have avoid := has.2
  simp only [ne_eq,Nat.testBit_or,Bool.or_eq_true,aspec,bspec,List.mem_singleton,not_or] at avoid
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  refine ⟨v,?_,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨free.1,Ne.symm avoid.2,Ne.symm avoid.1,free.2.1,free.2.2.1⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact free.2.2.2
  rw [show On [91,q,p,124,93] = On [q,p,91,124,93] by
    funext i; simp [On,or_assoc,or_comm,or_left_comm]]
  apply Safe.of_step
  · obtain ⟨r,hr⟩ : ∃ r, Free (On [q,p,91,124,93]) (On (v :: [33,31,0,62])) r := by
      apply Classical.byContradiction
      intro no
      have h := cover_length (l := List.finRange 125) (xs := [q,p,91,124,93] ++ (v :: [33,31,0,62]))
        (by decide +kernel) (by
          intro i _
          by_cases taken : i ∈ [q,p,91,124,93]
          · exact List.mem_append.mpr (.inl taken)
          exact List.mem_append.mpr (.inr (Classical.byContradiction (fun e => no ⟨i,taken,e⟩))))
      simp at h
    have fresh : r ∉ v :: 91 :: denied ∧ r ≠ p ∧ r ≠ q := by
      simp only [Free,On,denied,List.mem_cons,List.not_mem_nil,or_false,not_or] at hr ⊢
      exact ⟨⟨hr.2.1,hr.1.2.2.1,hr.1.2.2.2.1,hr.1.2.2.2.2,hr.2.2.2.1,
        hr.2.2.2.2.1,hr.2.2.2.2.2,hr.2.2.1⟩,hr.1.2.1,hr.1.1⟩
    obtain ⟨_,_,_,next⟩ := t p q r (finished_bit has.1 ok.2.2.1 fresh.1 fresh.2.1 fresh.2.2)
    exact fun win => next.noWin (win_mono (fun i hi => List.mem_cons_of_mem r hi) win)
  · right
    intro r hr
    have fresh : r ∉ v :: 91 :: denied ∧ r ≠ p ∧ r ≠ q := by
      simp only [Free,On,denied,List.mem_cons,List.not_mem_nil,or_false,not_or] at hr ⊢
      exact ⟨⟨hr.2.1,hr.1.2.2.1,hr.1.2.2.2.1,hr.1.2.2.2.2,hr.2.2.2.1,
        hr.2.2.2.2.1,hr.2.2.2.2.2,hr.2.2.1⟩,hr.1.2.1,hr.1.1⟩
    obtain ⟨z,a,b,next⟩ := t p q r (finished_bit has.1 ok.2.2.1 fresh.1 fresh.2.1 fresh.2.2)
    rw [put_on]
    exact ⟨next.noWin,.inr ⟨z,⟨a,b⟩,by rw [put_on]; exact next⟩⟩

def verified (m n : Nat) (p q : Cell) : Bool :=
  decide (Eligible p q) && ((finished (91::denied) m).testBit (index p q 0) &&
    ((m.testBit (index p q 91)) || n.testBit (index p q 0) || decide (p = 91 ∨ q = 91)))

theorem confirm (t : Table m) (extra : Extra n) {p q : Cell} (test : verified m n p q = true) :
    Safe (On [124,93,p,q]) (On [33,31,0,62]) := by
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at test
  obtain ⟨ok,normal,exception⟩ := test
  apply Safe.of_step (on_short (by simp))
  right
  intro r hr
  have fr : r ∉ denied ∧ r ≠ p ∧ r ≠ q := by
    simp only [denied,Free,On,List.mem_cons,List.not_mem_nil,or_false,not_or] at hr ⊢
    exact ⟨⟨hr.1.1,hr.1.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2,hr.2.1⟩,hr.1.2.2⟩
  have ans : ∃ z, z ∉ [r,q,p,124,93] ∧ z ∉ [33,31,0,62] ∧
      Safe (On [r,q,p,124,93]) (On (z :: [33,31,0,62])) := by
    by_cases e : r = 91
    · subst r
      rcases exception with (hit|more) | (e|e)
      · exact t p q 91 hit
      · exact extra p q ok (Ne.symm fr.2.1) (Ne.symm fr.2.2) more
      · exact False.elim (fr.2.1 e.symm)
      · exact False.elim (fr.2.2 e.symm)
    exact t p q r (finished_bit normal ok.2.2.1 (by
      rw [List.mem_cons,not_or]; exact ⟨e,fr.1⟩) fr.2.1 fr.2.2)
  obtain ⟨z,a,b,safe⟩ := ans
  rw [show Put (On [124,93,p,q]) r = On [r,q,p,124,93] by
    funext i; simp [Put,On,or_assoc,or_comm,or_left_comm]]
  exact ⟨safe.noWin,.inr ⟨z,⟨a,b⟩,by rw [put_on]; exact safe⟩⟩

theorem solve (t : Table m) (extra : Extra n) {pairs : List (Cell × Cell)}
    (test : pairs.all (fun e => verified m n e.1 e.2) = true) :
    ∀ e ∈ pairs, FamilyOpen.Flexible (On [124,93,e.1,e.2]) Outside.other := by
  intro e member
  have h : verified m n e.1 e.2 = true := List.all_eq_true.mp test e member
  have checked := h
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at checked
  exact of_safe checked.1 (confirm t extra h)

end Cube5.Mixed

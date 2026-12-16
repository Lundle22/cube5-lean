import Cube5.NetStampProjectFull

namespace Cube5.NetStamp.Project
open Network Packed QuadMask Delay Rows
variable {ms : Board} {x r u : Cell} {xs : List Cell}

def Rank (r u : Cell) (P : Word → Prop) : List Cell → Prop
  | [] => ∀ a b : Bool, (a || b) = true → ∃ f, P f ∧ ((a && f r) ^^ (b && f u)) = true
  | i :: l => (∃ f, P f ∧ f i = true) ∧ Rank r u (fun f => P f ∧ f i = false) l

theorem weaken {P Q : Word → Prop} (h : Rank r u P xs) (sub : ∀ f, P f → Q f) :
    Rank r u Q xs := by
  induction xs generalizing P Q with
  | nil =>
    intro a b nz
    obtain ⟨f,v,w⟩ := h a b nz
    exact ⟨f,sub f v,w⟩
  | cons x xs ih =>
    obtain ⟨⟨f,v,w⟩,tail⟩ := h
    exact ⟨⟨f,sub f v,w⟩,ih tail fun g ok => ⟨sub g ok.1,ok.2⟩⟩

theorem ranked (ok : Represents ms) (h : Rank r u (Span ms) xs) :
    (project xs ms).testBit (atPair r u) = true := by
  induction xs generalizing ms with
  | nil =>
    obtain ⟨f,hf,e⟩ := h true false rfl
    obtain ⟨m,hm,vm⟩ := detects hf (p := fun g => g r) rfl (fun _ _ _ => rfl) (by simpa using e)
    obtain ⟨l,hl,a⟩ := h false true rfl
    obtain ⟨n,hn,vn⟩ := detects hl (p := fun g => g u) rfl (fun _ _ _ => rfl) (by simpa using a)
    obtain ⟨p,hp,b⟩ := h true true rfl
    have lin : ∀ g h : Word, ∀ t, (addIf g h t r ^^ addIf g h t u) =
        ((g r ^^ g u) ^^ (t && (h r ^^ h u))) := by
      intro g h t
      exact (show ∀ a b c d t : Bool, ((a ^^ (t && c)) ^^ (b ^^ (t && d))) =
        ((a ^^ b) ^^ (t && (c ^^ d))) by decide) _ _ _ _ _
    obtain ⟨k,hk,vk⟩ := detects hp (p := fun g => g r ^^ g u) rfl lin (by simpa using b)
    rw [project,Double.grid,Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨puts hm ?_,puts hn ?_⟩,puts hk ?_⟩
    · exact (ok m hm r u).1.trans vm
    · exact (ok n hn r u).2.trans vn
    · simp only [Nat.testBit_xor,(ok k hk r u).1,(ok k hk r u).2,vk]
  | cons x xs ih =>
    obtain ⟨⟨f,hf,ex⟩,tail⟩ := h
    rw [project]
    split
    next e =>
      obtain ⟨m,hm,v⟩ := detects hf (p := fun g => g x) rfl (fun _ _ _ => rfl) ex
      exact absurd v (List.find?_eq_none.mp e _ hm)
    next v e =>
      apply ih (stepRep ok (List.mem_of_find?_eq_some e) x)
      apply weaken tail
      intro g hg
      have eq : addIf g (bitRow v) (g x) = g := by funext i; simp [addIf,hg.2]
      exact eq ▸ descend hg.1 v x

end Cube5.NetStamp.Project
#print axioms Cube5.NetStamp.Project.ranked

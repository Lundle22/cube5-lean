import Cube5.NetStampProject

namespace Cube5.NetStamp.Project
open Network Packed QuadMask Delay Rows
variable {ms : Board} {x r u : Cell} {v : Plane} {xs ys : List Cell}

theorem descend {f : Word} (hf : Span ms f) (v : Plane) (x : Cell) :
    Span (ms.map (reduceRow v x)) (addIf f (bitRow v) (f x)) := by
  induction ms generalizing f with
  | nil => intro i; simp [hf i,hf x,addIf]
  | cons m ms ih =>
    obtain ⟨g,b,hg,rfl⟩ := hf
    refine ⟨_,b,ih hg,?_⟩
    funext i
    simp only [addIf,rowBit]
    revert b
    generalize g i = a; generalize g x = c
    generalize bitRow v i = d; generalize bitRow m x = e; generalize bitRow m i = k
    cases a <;> cases c <;> cases d <;> cases e <;> cases k <;> decide

theorem detects {f : Word} (hf : Span ms f) {p : Word → Bool}
    (z : p (fun _ => false) = false)
    (lin : ∀ g h t, p (addIf g h t) = (p g ^^ (t && p h))) (val : p f = true) :
    ∃ m ∈ ms, p (bitRow m) = true := by
  induction ms generalizing f with
  | nil =>
    have off : f = fun _ => false := funext hf
    rw [off,z] at val; contradiction
  | cons m ms ih =>
    obtain ⟨g,b,hg,rfl⟩ := hf
    cases e : p (bitRow m) with
    | true => exact ⟨m,List.mem_cons_self,e⟩
    | false =>
      obtain ⟨u,h,l⟩ := ih hg (by simpa [lin,e] using val)
      exact ⟨u,List.mem_cons_of_mem _ h,l⟩

theorem indicator (ok : FreeBits ms xs) (z : Cell) (mem : z ∈ xs) :
    ∃ m ∈ ms, bitRow m z = true := by
  obtain ⟨f,hf,v⟩ := ok (fun _ => true)
  exact detects hf (p := fun g => g z) rfl (fun _ _ _ => rfl) (v z mem)

theorem puts {f : Plane → Nat} {m : Plane}
    (h : m ∈ ms) (hit : (f m).testBit (atPair r u) = true) :
    (Double.planeMask f ms).testBit (atPair r u) = true := by
  induction ms with
  | nil => cases h
  | cons m ms ih =>
    rw [Double.planeMask,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl|h
    · exact .inl hit
    exact .inr (ih h)

theorem complete (ok : Represents ms) (free : FreeBits ms (xs ++ [u,r]))
    (nd : (xs ++ [u,r]).Nodup) : (project xs ms).testBit (atPair r u) = true := by
  induction xs generalizing ms with
  | nil =>
    have ne : r ≠ u := Ne.symm (by simpa using nd)
    obtain ⟨m,hm,vm⟩ := indicator free r (by simp)
    obtain ⟨n,hn,vn⟩ := indicator free u (by simp)
    obtain ⟨f,hf,eq⟩ := free (fun i => decide (i = r))
    have lin : ∀ g h : Word, ∀ t, (addIf g h t r ^^ addIf g h t u) =
        ((g r ^^ g u) ^^ (t && (h r ^^ h u))) := by
      intro g h t
      exact (show ∀ a b c d t : Bool, ((a ^^ (t && c)) ^^ (b ^^ (t && d))) =
        ((a ^^ b) ^^ (t && (c ^^ d))) by decide) _ _ _ _ _
    obtain ⟨k,hk,vk⟩ := detects hf (p := fun g => g r ^^ g u) rfl lin (by
      simp [eq r (by simp),eq u (by simp),Ne.symm ne])
    rw [project,Double.grid,Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨puts hm ?_,puts hn ?_⟩,puts hk ?_⟩
    · exact (ok m hm r u).1.trans vm
    · exact (ok n hn r u).2.trans vn
    · simp only [Nat.testBit_xor,(ok k hk r u).1,(ok k hk r u).2,vk]
  | cons x xs ih =>
    rw [List.cons_append,List.nodup_cons] at nd
    rw [project]
    split
    next e =>
      obtain ⟨m,hm,v⟩ := indicator free x (by simp)
      exact absurd v (List.find?_eq_none.mp e _ hm)
    next v e =>
      apply ih (stepRep ok (List.mem_of_find?_eq_some e) x) _ nd.2
      intro w
      obtain ⟨f,hf,eq⟩ := free (fun i => if i = x then false else w i)
      refine ⟨_,descend hf v x,?_⟩
      intro i hi
      have ne : i ≠ x := fun e => nd.1 (e ▸ hi)
      simp [addIf,eq x (by simp),eq i (List.mem_cons_of_mem _ hi),ne]

end Cube5.NetStamp.Project
#print axioms Cube5.NetStamp.Project.complete

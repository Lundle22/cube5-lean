import Cube5.QuietOrbit

namespace Cube5.QuietPlans
open NetStamp Delay Book CenterTriangle

def PathToAnchor (x : Cell) :=
  ∃ v : View, Keeps v ∧ (v.f x).val = first x ∧ (∀ i, first (v.f i) = first i) ∧ Anchor (v.f x)

def Routes := ∀ x : Cell, Extra x → PathToAnchor x

variable {a b c : Cell}

theorem start (routes : Routes) (pa : Extra a) (pb : Extra b) (pc : Extra c)
    (ab : b ≠ a) (ac : c ≠ a) (bc : b ≠ c)
    (same : color b = color a) (next : color c = color a)
    (left : first a ≤ first b) (right : first a ≤ first c) : Covers [a,b,c] := by
  obtain ⟨v,ok,h,e,done⟩ := routes a pa
  apply v.covers ok
  apply done (v.f b) (v.f c) _ _ (fun k => bc (v.injective k))
  · exact ⟨v.extra pb,fun k => ab (v.injective k),by rw [(ok b).1,(ok a).1,same],
      by rw [h,e]; exact left⟩
  exact ⟨v.extra pc,fun k => ac (v.injective k),by rw [(ok c).1,(ok a).1,next],
    by rw [h,e]; exact right⟩

theorem all_of_routes (routes : Routes) : AllTriples := by
  intro a b c mono
  obtain ⟨nd,extra,same⟩ := mono
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have ea := extra a (by simp)
  have eb := extra b (by simp)
  have ec := extra c (by simp)
  have ab := same a (by simp) b (by simp)
  have ac := same a (by simp) c (by simp)
  have bc := same b (by simp) c (by simp)
  by_cases h : first a ≤ first b ∧ first a ≤ first c
  · exact start routes ea eb ec (Ne.symm nd.1.1) (Ne.symm nd.1.2) nd.2.1 ab.symm ac.symm h.1 h.2
  by_cases k : first b ≤ first c
  · apply exchange _ (start routes eb ea ec nd.1.1 (Ne.symm nd.2.1) nd.1.2 ab bc.symm (by omega) k)
    intro i; simp only [List.mem_cons,or_comm,or_left_comm,or_assoc]
  apply exchange _ (start routes ec ea eb nd.1.2 nd.2.1 nd.1.1 ac bc (by omega) (by omega))
  intro i; simp only [List.mem_cons,or_comm,or_left_comm,or_assoc]

def Origin (v : View) : Prop := Keeps v ∧ ∀ i, first (v.f i) = first i

instance (v : View) : Decidable (Origin v) := by unfold Origin; infer_instance

theorem route (x : Cell) (v : View) (ok : Origin v) (h : Anchor a)
    (e : v.f x = a ∧ a.val = first x) : PathToAnchor x :=
  ⟨v,ok.1,e.1 ▸ e.2,ok.2,e.1 ▸ h⟩

theorem connect (book : List Cell) (complete : ∀ x, Extra x → x ∈ book)
    (answered : ∀ x ∈ book, PathToAnchor x) : MainForced.Calm :=
  calm (all_of_routes (fun i h => answered i (complete i h)))

end Cube5.QuietPlans
#print axioms Cube5.QuietPlans.connect

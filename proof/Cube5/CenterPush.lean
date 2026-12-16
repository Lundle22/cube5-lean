import Cube5.CenterPushCore

namespace Cube5.CenterPush
open CenterTriangle Delay

/-- Only two ordinary eight-mark boards, up to relabeling. -/
structure Fallback (r : Rule) (a b e : Cell) : Prop where
  six : Rescue r 6 goal a
  sevenB : Rescue r 7 (Put goal a) b
  sevenE : Rescue r 7 (Put goal a) e
  eightB : Rescue r 8 (Put (Put goal a) b) e
  eightE : Rescue r 8 (Put (Put goal a) e) b

variable {r : Rule}

set_option maxHeartbeats 4000000

theorem start12 (rep : Finish r 12 41 56) (fallback : Fallback r 12 41 56) :
    R6 r 12 41 83 56 68 := by
  have lastB := last fallback.eightB rep (by unfold goal On Put; decide)
  have other : Finish r 12 56 41 := by
    unfold Finish board at rep ⊢
    rw [putSwitch (Put goal 12) 56 41]
    exact rep
  have lastE := last fallback.eightE other (by unfold goal On Put; decide)
  have secondB : R7 r 12 41 56 68 := by
    refine second fallback.sevenB lastB ?_ (by unfold goal On Put; decide)
    exact Ready.map lastB [.flipX,.flipY,.swapXY] (by unfold goal On Put; decide +kernel)
  have secondE : R7 r 12 56 41 83 := by
    refine second fallback.sevenE lastE ?_ (by unfold goal On Put; decide)
    exact Ready.map lastE [.flipX,.flipY,.inner,.swapXY] (by unfold goal On Put; decide +kernel)
  refine first fallback.six secondB ?_ secondE ?_ (by unfold goal On; decide)
  · exact Ready.map secondB [.inner] (by unfold goal On Put; decide +kernel)
  · exact Ready.map secondE [.inner] (by unfold goal On Put; decide +kernel)

theorem start20 (rep : Finish r 20 37 106) (fallback : Fallback r 20 37 106) :
    R6 r 20 37 87 106 118 := by
  have lastB := last fallback.eightB rep (by unfold goal On Put; decide)
  have other : Finish r 20 106 37 := by
    unfold Finish board at rep ⊢
    rw [putSwitch (Put goal 20) 106 37]
    exact rep
  have lastE := last fallback.eightE other (by unfold goal On Put; decide)
  have secondB : R7 r 20 37 106 118 := by
    refine second fallback.sevenB lastB ?_ (by unfold goal On Put; decide)
    exact Ready.map lastB [.flipX,.flipY,.swapXY] (by unfold goal On Put; decide +kernel)
  have secondE : R7 r 20 106 37 87 := by
    refine second fallback.sevenE lastE ?_ (by unfold goal On Put; decide)
    exact Ready.map lastE [.flipX,.flipY,.inner,.swapXY] (by unfold goal On Put; decide +kernel)
  refine first fallback.six secondB ?_ secondE ?_ (by unfold goal On; decide)
  · exact Ready.map secondB [.inner] (by unfold goal On Put; decide +kernel)
  · exact Ready.map secondE [.inner] (by unfold goal On Put; decide +kernel)

theorem main (face : Finish r 12 41 56) (corner : Finish r 20 37 106)
    (faceFallback : Fallback r 12 41 56) (cornerFallback : Fallback r 20 37 106) :
    Main := by
  have f1 := start12 face faceFallback
  have f2 : R6 r 64 31 93 42 82 :=
    Ready.map f1 [.flipX,.flipZ,.swapYZ,.swapXY] (by unfold goal On; decide +kernel)
  have f3 : R6 r 52 43 81 36 88 :=
    Ready.map f1 [.swapYZ] (by unfold goal On; decide +kernel)
  have c1 := start20 corner cornerFallback
  have c2 : R6 r 124 61 63 40 80 :=
    Ready.map c1 [.flipX,.flipZ,.swapYZ,.swapXY] (by unfold goal On; decide +kernel)
  have c3 : R6 r 100 57 67 46 98 :=
    Ready.map c1 [.swapYZ] (by unfold goal On; decide +kernel)
  intro xs s len calm
  apply Safe.of_step s.clear
  right
  intro p free
  have clear := calm p free
  rw [put_on] at clear ⊢
  refine ⟨clear,?_⟩
  have now := extend s free clear
  have size : (p :: xs).length = 6 := by simp [len]
  have one : Single (On (p :: xs)) goal := by
    intro i j g h
    exact gap_unique (xs := p :: xs) (fun _ m => m) (by omega)
      g.1.1 h.1.1 g.2 h.2 clear
  apply Classical.byContradiction
  intro no
  have hit {pool : List Cell} (route : Ready r goal 6 pool) :
      ∃ i ∈ pool, i ∈ p :: xs := by
    apply Classical.byContradiction
    intro none
    exact no (route _ now size one (.inl rfl) (fun i hi m => none ⟨i,hi,m⟩))
  obtain ⟨i,hi,mi⟩ := hit f1
  obtain ⟨j,hj,mj⟩ := hit f2
  obtain ⟨k,hk,mk⟩ := hit f3
  obtain ⟨l,hl,ml⟩ := hit c1
  obtain ⟨m,hm,mm⟩ := hit c2
  obtain ⟨t,ht,mt⟩ := hit c3
  have separate : [62,i,j,k,l,m,t].Nodup := by
    have seq {i j : Cell} {a b : List Cell} (u : i ∈ a) (v : j ∈ b)
        (dis : ∀ i ∈ a, ∀ j ∈ b, i ≠ j) : i ≠ j := dis i u j v
    have h0 : (62 : Cell) ∈ [62] := by simp
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨
      ⟨seq h0 hi (by decide +kernel), seq h0 hj (by decide +kernel), seq h0 hk (by decide +kernel), seq h0 hl (by decide +kernel), seq h0 hm (by decide +kernel), seq h0 ht (by decide +kernel)⟩,
      ⟨seq hi hj (by decide +kernel), seq hi hk (by decide +kernel), seq hi hl (by decide +kernel), seq hi hm (by decide +kernel), seq hi ht (by decide +kernel)⟩,
      ⟨seq hj hk (by decide +kernel), seq hj hl (by decide +kernel), seq hj hm (by decide +kernel), seq hj ht (by decide +kernel)⟩,
      ⟨seq hk hl (by decide +kernel), seq hk hm (by decide +kernel), seq hk ht (by decide +kernel)⟩,
      ⟨seq hl hm (by decide +kernel), seq hl ht (by decide +kernel)⟩,
      seq hm ht (by decide +kernel),
      by simp⟩
  have small := cover_length (xs := p :: xs) separate (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact now.center)
  rw [size] at small
  contradiction

end Cube5.CenterPush


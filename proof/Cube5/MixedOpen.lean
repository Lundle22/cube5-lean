import Cube5.MixedOpenGrid
import Cube5.FamilyOpenOrbit

namespace Cube5.MixedOpen
open Enter Outside FamilyOpen

/-- Select an orientation before seeing the fifth X mark. -/
def Selector (pairs : Cell → Cell → Prop) : Prop :=
  ∀ p q, p ∉ axis → q ∉ axis → q ≠ p →
    ∃ f g, LineAutomorphism f g ∧ other ∘ f = other ∧
      On [124,93] ∘ f = On [124,93] ∧ Eligible (f p) (f q) ∧ pairs (f p) (f q)

private abbrev fixed : List Cell := [33,124,93]

set_option maxHeartbeats 2000000 in
private theorem geometry : ∀ l ∈ lines, 0 ∈ l ∨ (∀ i ∈ danger, i ∈ l) ∨
    4 ≤ (l.filter fun i => i ∉ fixed).length := by
  decide +kernel

private theorem protects {p q : Cell} (ok : Eligible p q) :
    Quiet (Put (On [124,93,p,q]) 33) other := by
  intro h fh win
  obtain ⟨l,hl,fill⟩ := win
  have cover (i : Cell) (hi : i ∈ l) (diff : i ∉ fixed) : i ∈ [h,p,q] := by
    have hit := fill i hi
    simp only [Put,On,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with e|e|e|e|e|e
    · simp [e]
    · exact False.elim (diff (by simp [fixed,e]))
    · exact False.elim (diff (by simp [fixed,e]))
    · exact False.elim (diff (by simp [fixed,e]))
    · simp [e]
    · simp [e]
  rcases geometry l hl with zero | inside | large
  · have hp : 0 ≠ p := fun e => ok.1 (by simp [denied,← e])
    have hq : 0 ≠ q := fun e => ok.2.1 (by simp [denied,← e])
    have hh : 0 ≠ h := fun e => fh.2 (by simp [other,On,← e])
    have hit := cover 0 zero (by decide)
    simp [hp,hq,hh] at hit
  · have sub (i : Cell) (hi : i ∈ danger) : i ∈ [h,p,q] :=
      cover i (inside i hi) (by simp [danger] at hi; rcases hi with rfl|rfl|rfl <;> decide)
    have every (j : Cell) (mem : j ∈ [h,p,q]) : j ∈ danger := by
      apply Classical.byContradiction
      intro missing
      have small : danger.length ≤ ([h,p,q].erase j).length := by
        apply cover_length (by decide : danger.Nodup)
        intro i hi
        exact (List.mem_erase_of_ne (fun e : i = j => missing (e ▸ hi))).mpr (sub i hi)
      rw [List.length_erase_of_mem mem] at small
      exact (by decide : ¬ 3 ≤ 2) small
    exact ok.2.2.2 (every p (by simp)) (every q (by simp))
  · have small : (l.filter fun i => i ∉ fixed).length ≤ [h,p,q].length := by
      apply cover_length ((line_cells l hl).2.filter _)
      intro i hi
      obtain ⟨mem,out⟩ := List.mem_filter.mp hi
      exact cover i mem (of_decide_eq_true out)
    simp only [List.length_cons,List.length_nil] at small
    omega

theorem of_safe {p q : Cell} (ok : Eligible p q)
    (h : Safe (On [124,93,p,q]) (On [33,31,0,62])) :
    Flexible (On [124,93,p,q]) other := by
  have clear := protects ok
  have miss (z : Cell) (absent : z ∉ denied) : 33 ≠ z :=
    fun e => absent (by simp [denied,← e])
  refine ⟨33,⟨?_,by unfold other On; decide⟩,clear,?_,?_⟩
  · simp [On,miss p ok.1,miss q ok.2.1]
  · have calm : Quiet (On [33,31,0,62]) (On [124,93]) :=
      Certificate.protected_quiet (by decide +kernel)
    rw [show Put other 33 = On [33,31,0,62] from put_on _ _]
    intro i hi
    exact calm i ⟨hi.1, fun e => hi.2 (by
      simp [On] at e
      rcases e with rfl | rfl <;> simp [On])⟩
  · rw [show Put other 33 = On [33,31,0,62] from put_on _ _]
    exact h

theorem canonical {pairs : Cell → Cell → Prop} (grid : Grid pairs)
    {p q : Cell} (ok : Eligible p q) (used : pairs p q) :
    Flexible (On [124,93,p,q]) other := by
  apply of_safe ok
  have clear := protects ok
  rw [← show Put other 33 = On [33,31,0,62] from put_on _ _]
  · apply Safe.of_step (on_short (by simp))
    right
    intro r free
    have legal : Free (Put (On [124,93,p,q]) 33) other r :=
      ⟨fun e => e.elim (fun eq => free.2 (.inl eq)) free.1, fun z => free.2 (.inr z)⟩
    have noWin : ¬ Win (Put (On [124,93,p,q]) r) :=
      fun w => clear r legal (win_mono (fun _ e => e.imp_right Or.inr) w)
    have rp : r ≠ p := fun e => free.1 (by simp [On,e])
    have rq : r ≠ q := fun e => free.1 (by simp [On,e])
    have off : r ∉ denied := by
      intro e
      simp [denied] at e
      rcases e with rfl|rfl|rfl|rfl|rfl|rfl
      · exact free.1 (by simp [On])
      · exact free.1 (by simp [On])
      all_goals exact free.2 (by unfold Put other On; decide)
    have perm : Put (On [124,93,p,q]) r = On [124,93,p,q,r] := by
      funext j
      simp [On,Put,or_assoc,or_comm,or_left_comm]
    refine ⟨noWin,?_⟩
    rw [perm,show Put other 33 = On [33,31,0,62] from put_on _ _]
    exact grid p q ok used r off rp rq

theorem of_selector {pairs : Cell → Cell → Prop} (sel : Selector pairs) (grid : Grid pairs) :
    ReducedChoices mixed other := by
  rintro _ ⟨ys,len,c,rfl⟩ _
  obtain ⟨p,q,rfl⟩ : ∃ p q, ys = [p,q] := by
    cases ys with
    | nil => simp at len
    | cons p tail =>
      cases tail with
      | nil => simp at len
      | cons q tail =>
        have empty : tail = [] := by simpa using len
        exact ⟨p,q,by rw [empty]⟩
  have px : p ∉ axis := fun e => c.2 p e (by simp)
  have qx : q ∉ axis := fun e => c.2 q e (by simp)
  have neq : q ≠ p := Ne.symm (by simpa using c.1)
  obtain ⟨f,g,iso,b,a,ok,used⟩ := sel p q px qx neq
  have plan := (canonical grid ok used).relabel iso
  have moved (i j : Cell) : On [124,93,i,j] = Put (Put (On [124,93]) i) j := by
    funext r
    simp [On,Put,or_assoc,or_comm,or_left_comm]
  rw [moved, ← iso.put, ← iso.put, a, b, ← moved] at plan
  exact plan

def Stable (f : Cell → Cell) : Prop :=
  ∃ g, LineAutomorphism f g ∧ other ∘ f = other ∧ On [124,93] ∘ f = On [124,93]

theorem Stable.comp {f g : Cell → Cell} (hf : Stable f) (hg : Stable g) :
    Stable (f ∘ g) := by
  obtain ⟨r,fr,bf,af⟩ := hf
  obtain ⟨s,gs,bg,ag⟩ := hg
  refine ⟨_,fr.comp gs,?_,?_⟩
  · change (other ∘ f) ∘ g = other
    rw [bf,bg]
  · change (On [124,93] ∘ f) ∘ g = On [124,93]
    rw [af,ag]

private theorem basic {f : Cell → Cell} (iso : LineAutomorphism f f)
    (check : ∀ p ∈ List.finRange 125, (other (f p) ↔ other p) ∧
     (On [124,93] (f p) ↔ On [124,93] p)) : Stable f :=
  ⟨f,iso,funext fun p => propext (check p (in_board p)).1,
    funext fun p => propext (check p (in_board p)).2⟩

private abbrev xy := CubeMove.swapXY.act
private abbrev yz := CubeMove.swapYZ.act
private abbrev xz := xy ∘ yz ∘ xy

private theorem isXY : Stable xy :=
  basic CubeMove.swapXY.symmetry (by unfold other On; decide +kernel)
private theorem isYZ : Stable yz :=
  basic CubeMove.swapYZ.symmetry (by unfold other On; decide +kernel)
private theorem isLayers : Stable CubeMove.layers.act :=
  basic CubeMove.layers.symmetry (by unfold other On; decide +kernel)

noncomputable def rotations : List (Cell → Cell) := [id,xy,xz,yz,xy ∘ yz,yz ∘ xy]
noncomputable def moves : List (Cell → Cell) :=
  rotations ++ rotations.map (fun f => CubeMove.layers.act ∘ f)

theorem stable {f : Cell → Cell} (inList : f ∈ moves) : Stable f := by
  have simple (r : Cell → Cell) (m : r ∈ rotations) : Stable r := by
    simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,LineAutomorphism.identity,rfl,rfl⟩
    · exact isXY
    · exact isXY.comp (isYZ.comp isXY)
    · exact isYZ
    · exact isXY.comp isYZ
    · exact isYZ.comp isXY
  rcases List.mem_append.mp inList with old | moved
  · exact simple _ old
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp moved
  exact isLayers.comp (simple _ hr)

def FiniteSelector (pairs : Cell → Cell → Prop) : Prop :=
  ∀ p q, p ∉ axis → q ∉ axis → q ≠ p →
    ∃ f ∈ moves, Eligible (f p) (f q) ∧ pairs (f p) (f q)

theorem selector {pairs : Cell → Cell → Prop} (h : FiniteSelector pairs) :
    Selector pairs := by
  intro p q hp hq ne
  obtain ⟨f,mem,ok⟩ := h p q hp hq ne
  obtain ⟨g,iso,b,a⟩ := stable mem
  exact ⟨f,g,iso,b,a,ok⟩

theorem of_finite {pairs : Cell → Cell → Prop} (h : FiniteSelector pairs)
    (grid : Grid pairs) : ReducedChoices mixed other :=
  of_selector (selector h) grid

private abbrev blocked : List Cell := [33,3,63,123]

private theorem separated : ∀ p ∈ List.finRange 125,
    (p ∈ blocked → xy p ∉ blocked ∧ xz p ∉ blocked) ∧
    (xy p ∈ blocked → xz p ∉ blocked) := by
  decide +kernel

theorem unrestricted : FiniteSelector (fun _ _ => True) := by
  intro p q hp hq ne
  have choose (f : Cell → Cell) (use : f ∈ moves)
      (left : f p ∉ blocked) (right : f q ∉ blocked) :
      ∃ g ∈ moves, Eligible (g p) (g q) ∧ True := by
    obtain ⟨g,iso,b,a⟩ := stable use
    have off (x : Cell) (away : x ∉ axis) (clear : f x ∉ blocked) : f x ∉ denied := by
      intro hit
      have inside : On [124,93] (f x) ∨ other (f x) ∨ f x = 33 := by
        simpa [On,denied,other,or_assoc] using hit
      rcases inside with ex | ex | ex
      · have seen : On [124,93] x := by rw [← a]; exact ex
        simp [On] at seen
        rcases seen with e|e <;> exact away (by simp [axis,e])
      · have seen : other x := by rw [← b]; exact ex
        simp [other,On] at seen
        rcases seen with e|e|e <;> exact away (by simp [axis,e])
      · exact clear (by simp [blocked,ex])
    refine ⟨f,use,⟨off p hp left,off q hq right,?_,?_⟩,trivial⟩
    · intro eq
      exact ne (by simpa only [iso.left] using congrArg g eq)
    · exact fun e => False.elim (left (List.mem_cons_of_mem 33 e))
  have dp := separated p (in_board p)
  have dq := separated q (in_board q)
  by_cases a : p ∈ blocked
  · by_cases b : xy q ∈ blocked
    · exact choose xz (by simp [moves,rotations]) (dp.1 a).2 (dq.2 b)
    · exact choose xy (by simp [moves,rotations]) (dp.1 a).1 b
  by_cases b : q ∈ blocked
  · by_cases c : xy p ∈ blocked
    · exact choose xz (by simp [moves,rotations]) (dp.2 c) (dq.1 b).2
    · exact choose xy (by simp [moves,rotations]) c (dq.1 b).1
  exact choose id (by simp [moves,rotations]) a b

theorem all (grid : Grid (fun _ _ => True)) : ReducedChoices mixed other :=
  of_finite unrestricted grid

end Cube5.MixedOpen


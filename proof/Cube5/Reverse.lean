import Cube5.Symmetry
import Cube5.Certificate
import Cube5.Predecessor

namespace Cube5.Reverse

open Delay

/-- Eleven O7 decisions. Each conjunct requires a continuation for every
    legal X8 choice, including those outside the two exceptional boards. -/
def Checked : Prop :=
  Answer (On [12,17,22,62,72,87,92]) (On [0,41,64,83,91,100]) ∧
  Answer (On [12,17,22,62,72,87,122]) (On [0,41,64,83,91,100]) ∧
  Answer (On [12,17,22,62,72,92,122]) (On [0,41,64,83,91,100]) ∧
  Answer (On [12,22,62,72,87,92,122]) (On [0,41,64,83,91,100]) ∧
  Answer (On [17,22,62,72,87,92,122]) (On [0,41,64,83,91,100]) ∧
  Answer (On [12,17,22,42,62,72,92]) (On [0,41,64,83,91,100]) ∧
  Answer (On [12,17,22,42,62,72,122]) (On [0,41,64,83,91,100]) ∧
  Answer (On [12,22,42,62,72,92,122]) (On [0,41,64,83,91,100]) ∧
  Answer (On [17,22,42,62,72,92,122]) (On [0,41,64,83,91,100]) ∧
  Answer (On [22,62,72,82,87,107,112]) (On [0,33,64,83,91,100]) ∧
  Answer (On [22,32,62,72,82,107,112]) (On [0,33,64,83,91,100])

/-- C coordinates, with the exceptional X mark written first. -/
def late (z : Cell) : List Cell := [z,7,12,22,32,62,72,122]

def originalSix : List Cell := [0,33,41,64,83,100]

/-- The two X sets in the orientation where the sixth O move was 33. -/
def projected (z : Cell) : List Cell := (late z).map CubeMove.flipZ.act

def actualSix : List Cell := [0,33,64,83,91,100]

/-- Exchange the inner layers and reflect the third coordinate. -/
def mirror : Cell → Cell := CubeMove.flipZ.act ∘ CubeMove.inner.act

private theorem mirrorIso : LineAutomorphism mirror mirror := by
  have eq : CubeMove.inner.act ∘ CubeMove.flipZ.act = mirror := by
    have all : ∀ i ∈ List.finRange 125, CubeMove.inner.act (CubeMove.flipZ.act i) = mirror i :=
      by decide +kernel
    funext i
    exact all i (in_board i)
  have iso := CubeMove.flipZ.symmetry.comp CubeMove.inner.symmetry
  rw [eq] at iso
  exact iso

private theorem pull {f : Cell → Cell} (iso : LineAutomorphism f f)
    {xs ys : List Cell}
    (agrees : (∀ i ∈ xs, f i ∈ ys) ∧ ∀ i ∈ ys, f i ∈ xs) :
    On ys ∘ f = On xs := by
  funext i
  apply propext
  refine ⟨?_, agrees.1 i⟩
  intro h
  have member := agrees.2 (f i) h
  rwa [iso.left] at member

/-- In particular, the returned O mark is legal on the actual board. -/
theorem transfer {f : Cell → Cell} (iso : LineAutomorphism f f)
    {xs ys us vs : List Cell}
    (solution : Answer (On us) (On vs))
    (xmap : (∀ i ∈ xs, f i ∈ us) ∧ ∀ i ∈ us, f i ∈ xs)
    (omap : (∀ i ∈ ys, f i ∈ vs) ∧ ∀ i ∈ vs, f i ∈ ys) :
    Answer (On xs) (On ys) := by
  rw [← pull iso xmap, ← pull iso omap]
  rcases solution with terminal | ⟨q, legal, safe⟩
  · exact .inl fun i hi => terminal (f i) hi
  refine .inr ⟨f q, ?_, ?_⟩
  · change Free (On us) (On vs) (f (f q))
    rwa [iso.left]
  rw [iso.put, iso.left]
  exact safe.relabel iso

private theorem normalized {xs us : List Cell}
    (solution : Answer (On us) (On [0,41,64,83,91,100]))
    (xmap : (∀ i ∈ xs, mirror i ∈ us) ∧ ∀ i ∈ us, mirror i ∈ xs) :
    Answer (On xs) (On actualSix) :=
  transfer mirrorIso solution xmap (by decide +kernel)

private theorem direct {xs us : List Cell}
    (solution : Answer (On us) (On [0,33,64,83,91,100]))
    (xmap : (∀ i ∈ xs, i ∈ us) ∧ ∀ i ∈ us, i ∈ xs) :
    Answer (On xs) (On actualSix) :=
  transfer LineAutomorphism.identity solution xmap (by decide +kernel)
/-- Of the 16 potential deletions, removing the opening 62 or X72 is
    impossible in either case. The 12 eligible deletions give 11 jobs. -/
theorem projected_answer (jobs : Checked) {z p : Cell}
    (which : z = 37 ∨ z = 82) (last : p ∈ projected z)
    (center : p ≠ 62) (earlier : p ≠ 72) :
    Answer (On ((projected z).erase p)) (On actualSix) := by
  obtain ⟨j1,j2,j3,j4,j5,j6,j7,j8,j9,j10,j11⟩ := jobs
  rcases which with rfl | rfl
  · have cells : projected 37 = [87,107,112,122,82,62,72,22] := by decide +kernel
    rw [cells] at last ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at last
    rcases last with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact normalized j3 (by decide +kernel)
    · exact normalized j4 (by decide +kernel)
    · exact normalized j5 (by decide +kernel)
    · exact direct j10 (by decide +kernel)
    · exact normalized j2 (by decide +kernel)
    · contradiction
    · contradiction
    · exact normalized j1 (by decide +kernel)
  · have cells : projected 82 = [32,107,112,122,82,62,72,22] := by decide +kernel
    rw [cells] at last ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at last
    rcases last with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact normalized j3 (by decide +kernel)
    · exact normalized j8 (by decide +kernel)
    · exact normalized j9 (by decide +kernel)
    · exact direct j11 (by decide +kernel)
    · exact normalized j7 (by decide +kernel)
    · contradiction
    · contradiction
    · exact normalized j6 (by decide +kernel)

theorem canonical_answer (jobs : Checked) {z p : Cell}
    (which : z = 37 ∨ z = 82) (last : p ∈ late z)
    (center : p ≠ 62) (earlier : p ≠ 72) :
    Answer (On ((late z).erase p)) (On originalSix) := by
  have iso := CubeMove.flipZ.symmetry
  have avoid (i : Cell) (same : CubeMove.flipZ.act i = i) (ne : p ≠ i) :
      CubeMove.flipZ.act p ≠ i := by
    intro eq
    apply ne
    rw [← iso.left p, eq, same]
  have projectedLast : CubeMove.flipZ.act p ∈ projected z :=
    List.mem_map.mpr ⟨p,last,rfl⟩
  have actual := projected_answer jobs which projectedLast
    (avoid 62 (by decide +kernel) center) (avoid 72 (by decide +kernel) earlier)
  apply transfer iso actual _ (by decide +kernel)
  have nd : (late z).Nodup ∧ (projected z).Nodup := by
    rcases which with rfl | rfl <;> decide +kernel
  constructor
  · intro i hi
    obtain ⟨ne,member⟩ := nd.1.mem_erase_iff.mp hi
    exact nd.2.mem_erase_iff.mpr
      ⟨fun eq => ne (by simpa only [iso.left] using congrArg CubeMove.flipZ.act eq),
        List.mem_map.mpr ⟨i,member,rfl⟩⟩
  · intro i hi
    obtain ⟨ne,member⟩ := nd.2.mem_erase_iff.mp hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp member
    rw [iso.left]
    exact nd.1.mem_erase_iff.mpr ⟨fun eq => ne (congrArg _ eq),hj⟩

/-- The actual integer inputs from Handoff/late.txt, in C coordinates. -/
theorem original_masks :
    lineMask (late 37) = 5316911983139668218593397270932099200 ∧
    lineMask (late 82) = 5316911983144503921871855650191970432 := by
  decide +kernel

abbrev five : Marks := On [0,64,83,91,100]
abbrev order6 : List Cell := [72,33,41,37,29,45]

/-- Both C routes from Bridge/links.py. In the second route the intended
    O6 is 41, requiring X to hold the skipped preference 33. -/
def Routed (x : Marks) : Prop :=
  ∃ z : Cell, (z = 37 ∨ z = 82) ∧
    (x = On (projected z) ∨ (x = On ((late z).map CubeMove.inner.act) ∧ x 33))

theorem only_first_route {x : Marks} (routed : Routed x) :
    ∃ z, (z = 37 ∨ z = 82) ∧ x = On (projected z) := by
  obtain ⟨z,which,eq | ⟨eq,hit⟩⟩ := routed
  · exact ⟨z,which,eq⟩
  rw [eq] at hit
  have no : 33 ∉ (late z).map CubeMove.inner.act := by
    rcases which with rfl | rfl <;> decide +kernel
  exact (no hit).elim

private theorem previous {a : Marks} {p z : Cell}
    (which : z = 37 ∨ z = 82) (fresh : ¬ a p)
    (endBoard : Put a p = On (projected z)) :
    a = On ((projected z).erase p) := by
  have nd : (projected z).Nodup := by
    rcases which with rfl | rfl <;> decide +kernel
  calc
    a = remove (Put a p) p := (remove_put fresh).symm
    _ = remove (On (projected z)) p := by rw [endBoard]
    _ = On ((projected z).erase p) := remove_on nd p

private theorem no_delay {a : Marks} {p z : Cell}
    (which : z = 37 ∨ z = 82)
    (endBoard : Put a p = On (projected z)) :
    ¬ Win a ∧ Quiet a (On actualSix) := by
  have protectedBoard : Certificate.protectedLines (projected z) actualSix = true := by
    rcases which with rfl | rfl <;> decide +kernel
  have quiet := Certificate.protected_quiet protectedBoard
  have noWin : ¬ Win (On (projected z)) := by
    have available : Free (On (projected z)) (On actualSix) 1 := by
      unfold Free On
      rcases which with rfl | rfl <;> decide +kernel
    exact fun w => quiet 1 available (win_mono (fun _ hit => Or.inr hit) w)
  rw [← endBoard] at quiet noWin
  refine ⟨fun w => noWin (win_mono (fun _ hit => Or.inr hit) w), ?_⟩
  intro j free w
  by_cases eq : j = p
  · subst j; exact noWin w
  exact quiet j ⟨fun h => h.elim eq free.1,free.2⟩
    (win_mono (fun _ e => Or.imp_right Or.inr e) w)

/-- If a proposed continuation would reach either exception, solve the
    entire O7 turn at once. The one-slot delay is impossible on this
    parent. The actual O7 choice can therefore use the verified answer. -/
theorem all_predecessors (jobs : Checked) {a actual : Marks} {p u v : Cell}
    (center : a 62) (pre : First a five order6 u)
    (pos : Position a five [u] actual)
    (legal : Free a (Put (Board five [u]) v) p)
    (lateStep : Routed (Put a p)) :
    ¬ Win a ∧ actual = On actualSix ∧ Answer a actual := by
  obtain ⟨z,which,eq⟩ := only_first_route lateStep
  have last : p ∈ projected z := by
    change On (projected z) p
    rw [← eq]
    exact Or.inl rfl
  have older : a 72 := by
    by_cases held : a 72
    · exact held
    have primary : First a five order6 72 :=
      .take ⟨held, by unfold five On; decide⟩
    have same := pre.unique primary
    have present : On (projected z) 72 := by
      rcases which with rfl | rfl <;> unfold On <;> decide +kernel
    rw [← eq] at present
    have taken : 72 = p := present.resolve_right held
    exact (legal.2 (.inr (.inl (taken.symm.trans same.symm)))).elim
  have unclaimed : ¬ a 33 := by
    have miss : ¬ On (projected z) 33 := by
      rcases which with rfl | rfl <;> unfold On <;> decide +kernel
    rw [← eq] at miss
    exact fun e => miss (.inr e)
  have target : First a five order6 33 :=
    .skip (fun f => f.1 older) (.take ⟨unclaimed,by unfold five On; decide⟩)
  have chosen := pre.unique target
  subst u
  have board : Board five [33] = On actualSix := by
    rw [Board,Board,put_on]
    funext i
    simp [On,actualSix,or_left_comm]
  obtain ⟨now,quiet⟩ := no_delay which eq
  have same : actual = On actualSix := by
    apply Eq.trans _ board
    apply pos.of_quiet
    rw [board]
    exact fun j g => quiet j g.1 g.2
  have keep := projected_answer jobs which last
    (fun e => legal.1 (e.symm ▸ center)) (fun e => legal.1 (e.symm ▸ older))
  exact ⟨now,same,by rw [same,previous which legal.1 eq]; exact keep⟩

/-- A 41-then-57 transfer has 33 already occupied by X. -/
theorem required_skip {x : Marks} (prior : First x five order6 41) : x 33 := by
  by_cases held : x 72
  · by_cases h : x 33
    · exact h
    have other : First x five order6 33 :=
      .skip (fun f => f.1 held) (.take ⟨h,by unfold five On; decide⟩)
    exact ((by decide : (41 : Cell) ≠ 33) (prior.unique other)).elim
  · have other : First x five order6 72 := .take ⟨held,by unfold five On; decide⟩
    exact ((by decide : (41 : Cell) ≠ 72) (prior.unique other)).elim

theorem all_routes {x : Marks} {z : Cell} (which : z = 37 ∨ z = 82)
    (route : x = On (projected z) ∨
      (x = On ((late z).map CubeMove.inner.act) ∧ First x five order6 41)) : Routed x :=
  ⟨z,which,route.imp_right (fun e => ⟨e.1,required_skip e.2⟩)⟩

end Cube5.Reverse

import Cube5.Enter

namespace Cube5.Outside

open Enter Delay

/-- A defense on O's turn. Preserve the forced block as a valid response. -/
def Hold (a b : Marks) : Prop :=
  ¬ Win a ∧ Answer a b ∧ ∀ h, Gap a b h → Safe a (Put b h)

abbrev full : Marks := Put base 31
abbrev other : Marks := On [31,0,62]
abbrev wings : List Cell := [33,41,81]

def Double (b : Marks) (t : Cell) : Prop :=
  ∀ xs : List Cell, xs.length = 3 → Clear xs → 33 ∉ xs →
    Hold (On (t :: 93 :: xs)) (Put b 33)

def Single : Prop :=
  ∀ xs : List Cell, xs.length = 4 → Clear xs → ¬ Win (On (93 :: xs)) →
    Hold (On (93 :: xs)) full

structure Cases : Prop where
  one : Single
  twoInner : Double base 31
  mixed : Double other 124

variable {a b : Marks} {xs : List Cell} {h t p i : Cell}

private theorem answer_map {f g : Cell → Cell} (iso : LineAutomorphism f g)
    (ans : Answer a b) : Answer (a ∘ f) (b ∘ f) := by
  rcases ans with no | ⟨q, free, safe⟩
  · exact .inl fun i hi => no (f i) hi
  refine .inr ⟨g q, ?_, ?_⟩
  · change Free a b (f (g q))
    rwa [iso.right]
  rw [iso.put, iso.right]
  exact safe.relabel iso

private theorem hold_map {f g : Cell → Cell} (iso : LineAutomorphism f g)
    (ans : Hold a b) : Hold (a ∘ f) (b ∘ f) := by
  refine ⟨fun w => ans.1 ((iso.win a).mp w), answer_map iso ans.2.1, ?_⟩
  intro h gap
  have win := gap.2
  rw [iso.put, iso.win] at win
  rw [iso.put]
  exact (ans.2.2 _ ⟨gap.1, win⟩).relabel iso

private theorem clear_map {f : Cell → Cell} (iso : LineAutomorphism f f)
    (ax : ∀ j ∈ axis, f j ∈ axis) (c : Clear xs) :
    Clear (xs.map f) ∧ On (xs.map f) ∘ f = On xs := by
  have eq (u v : Cell) : f u = f v ↔ u = v :=
    ⟨fun e => by simpa only [iso.left] using congrArg f e, congrArg f⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact List.Pairwise.map f (fun {x y} ne hit => ne ((eq _ _).mp hit)) c.1
  · intro j hj hit
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hit
    have e := ax (f u) hj
    rw [iso.left] at e
    exact c.2 u e hu
  · funext j
    simp [On, eq]

private theorem wing {f : Cell → Cell} (iso : LineAutomorphism f f)
    (fixA : ∀ j ∈ axis, f j = j) (fixB : b ∘ f = b)
    (fixed : f t = t) (double : Double b t)
    (len : xs.length = 3) (c : Clear xs) (free : f 33 ∉ xs) :
    Hold (On (t :: 93 :: xs)) (Put b (f 33)) := by
  obtain ⟨mapped, pulled⟩ := clear_map iso (fun i hi => (fixA i hi).symm ▸ hi) c
  have miss : 33 ∉ xs.map f := by
    intro hit
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp hit
    exact free (by rw [← eq, iso.left]; exact hi)
  have h := hold_map iso (double (xs.map f) (by simp [len]) mapped miss)
  rw [← put_on, ← put_on, ← fixed, ← fixA 93 (by decide), ← iso.put, ← iso.put,
      pulled, put_on, put_on] at h
  have r := iso.put b (f 33)
  rw [iso.left, fixB] at r
  rwa [r]

private theorem wing_any (double : Double b t)
    (supported : ∀ j, b j → j ∈ axis) (ht : t ∈ axis)
    (len : xs.length = 3) (c : Clear xs) (hi : i ∈ wings) (free : i ∉ xs) :
    Hold (On (t :: 93 :: xs)) (Put b i) := by
  have go (f : Cell → Cell) (iso : LineAutomorphism f f) (fixA : ∀ j ∈ axis, f j = j)
      (eq : f 33 = i) : Hold (On (t :: 93 :: xs)) (Put b i) := by
    have fixB : b ∘ f = b := by
      funext j
      apply propext
      constructor
      · intro h
        have e := fixA _ (supported (f j) h)
        rw [iso.left] at e
        exact e.symm ▸ (show b (f j) from h)
      · intro h
        change b (f j)
        rwa [fixA _ (supported j h)]
    rw [← eq]
    exact wing iso fixA fixB (fixA _ ht) double len c (eq.symm ▸ free)
  simp only [wings, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact double xs len c free
  · exact go _ CubeMove.swapXY.symmetry (by decide +kernel) (by decide +kernel)
  · have iso := CubeMove.swapXY.symmetry.comp
      (CubeMove.swapYZ.symmetry.comp CubeMove.swapXY.symmetry)
    exact go (CubeMove.swapXY.act ∘ CubeMove.swapYZ.act ∘ CubeMove.swapXY.act)
        iso (by decide +kernel) (by decide +kernel)

private theorem available (len : xs.length = 2) : ∃ j ∈ wings, j ∉ xs := by
  apply Classical.byContradiction
  intro no
  have bad := cover_length (l := wings) (xs := xs) (by decide)
    (fun j hj => Classical.byContradiction (fun e => no ⟨j,hj,e⟩))
  rw [len] at bad
  exact (by decide : ¬ wings.length ≤ 2) bad

private theorem wing_free (hi : i ∈ wings) : i ∉ axis := by
  have test : ∀ j ∈ wings, j ∉ axis := by decide
  exact test i hi

private theorem wing_gap (len : xs.length = 3)
    (gap : Gap (On (93 :: xs)) b h) : ∃ j ∈ wings, j ∉ xs := by
  apply Classical.byContradiction
  intro no
  obtain ⟨l,hl,fill⟩ := gap.2
  have impossible : ∀ l ∈ lines, ∃ j ∈ wings, j ∉ l := by decide +kernel
  obtain ⟨j,hj,away⟩ := impossible l hl
  apply no
  refine ⟨j,hj,?_⟩
  intro hit
  have member : j ∈ h :: 93 :: xs := by simp [hit]
  have bound : l.length ≤ ((h :: 93 :: xs).erase j).length := by
    apply cover_length (line_cells _ hl).2
    intro k hk
    apply (List.mem_erase_of_ne (fun e : k = j => away (e ▸ hk))).mpr
    exact List.mem_cons.mpr (fill k hk)
  rw [List.length_erase_of_mem member, (line_cells _ hl).1] at bound
  simp [len] at bound

/-- When two diagonal points are occupied by X, O4 takes a free inner
    point from one of three other diagonals. -/
private theorem double_four (double : Double b t)
    (supported : ∀ j, b j → j ∈ axis) (ht : t ∈ axis)
    (len : xs.length = 2) (c : Clear xs)
    (cover : ∀ j ∈ axis, j = t ∨ j = 93 ∨ b j) :
    Answer (On (t :: 93 :: xs)) b := by
  obtain ⟨i,hi,miss⟩ := available len
  have off := wing_free hi
  have free : Free (On (t :: 93 :: xs)) b i := by
    refine ⟨?_, fun h => off (supported i h)⟩
    simp only [On, List.mem_cons, not_or]
    exact ⟨fun e => off (e.symm ▸ ht), fun e => off (e.symm ▸ (by decide : (93 : Cell) ∈ axis)), miss⟩
  refine .inr ⟨i, free, Safe.of_step (on_short (by simp [len])) (.inr ?_)⟩
  intro j legal
  have away : j ∉ axis := by
    intro hit
    rcases cover j hit with e | e | old
    · exact legal.1 (List.mem_cons.mpr (.inl e))
    · exact legal.1 (by simp [On, e])
    · exact legal.2 (.inr old)
  have swap : Put (On (t :: 93 :: xs)) j = On (t :: 93 :: j :: xs) := by
    funext k
    simp only [On, Put, List.mem_cons]
    simp only [or_left_comm, or_assoc, or_comm]
  have keep := wing_any double supported ht (xs := j :: xs)
    (by simp [len]) (c.cons (fun m => legal.1 (by simp [On,m])) away)
    hi (by simp [miss]; exact fun e => legal.2 (.inl e.symm))
  rw [swap]
  exact ⟨keep.1, keep.2.1⟩

private theorem restore (a b : Marks) (h t : Cell)
    (gap : Gap a b h) (openT : Free a b t) (diff : t ≠ h)
    (defend : Hold a (Put b t)) : Answer a (Put b h) := by
  refine .inr ⟨t, ⟨openT.1, fun e => e.elim diff openT.2⟩, ?_⟩
  have comm : Put (Put b h) t = Put (Put b t) h := by
    funext i
    exact propext or_left_comm
  rw [comm]
  exact defend.2.2 h ⟨⟨gap.1.1, fun e => e.elim (Ne.symm diff) gap.1.2⟩, gap.2⟩

private theorem quiet_four {a : Marks} (sub : ∀ i, a i → i ∈ xs)
    (len : xs.length = 4) (clear : ¬ Win a) (gap : Gap a b h) :
    Quiet a (Put b h) := by
  intro p hp win
  exact hp.2 (.inl (gap_unique sub (by omega) hp.1 gap.1.1 win gap.2 clear))

private theorem four (single : Single) (double : Double b t)
    (supported : ∀ j, b j → j ∈ axis) (ht : t ∈ axis)
    (cover : ∀ j ∈ axis, j = t ∨ j = 93 ∨ b j)
    (freeT : ¬ b t) (distinct : t ≠ 93) (board : Put b t = full)
    (len : xs.length = 3) (c : Clear xs) :
    Answer (On (93 :: xs)) b := by
  have clear : ¬ Win (On (93 :: xs)) := on_short (by simp [len])
  have fresh : Free (On (93 :: xs)) b t :=
    ⟨by simp [On, distinct, c.2 t ht], freeT⟩
  have choose : ∃ h, Free (On (93 :: xs)) b h ∧ Quiet (On (93 :: xs)) (Put b h) ∧
      (h ≠ t → Gap (On (93 :: xs)) b h) := by
    by_cases danger : ∃ j, Gap (On (93 :: xs)) b j
    · obtain ⟨j,g⟩ := danger
      exact ⟨j,g.1,quiet_four (xs := 93 :: xs) (fun _ e => e) (by simp [len]) clear g,fun _ => g⟩
    · exact ⟨t,fresh,fun j hj w => danger ⟨j, ⟨hj.1, fun e => hj.2 (.inr e)⟩,w⟩,
        fun e => (e rfl).elim⟩
  obtain ⟨h,fh,quiet,forced⟩ := choose
  refine .inr ⟨h,fh,Safe.of_step clear (.inr ?_)⟩
  intro j legal
  have now := quiet j legal
  refine ⟨now, ?_⟩
  have gap (ne : h ≠ t) : Gap (Put (On (93 :: xs)) j) b h := by
    have g := forced ne
    exact ⟨⟨fun e => e.elim (fun eq => legal.2 (.inl eq.symm)) fh.1, fh.2⟩,
      win_mono (fun _ e => Or.imp_right Or.inr e) g.2⟩
  by_cases steal : j = t
  · subst j
    have ne : h ≠ t := fun eq => legal.2 (.inl eq.symm)
    obtain ⟨i,hi,miss⟩ := wing_gap len (forced ne)
    have off := wing_free hi
    have free : Free (Put (On (93 :: xs)) t) b i :=
      ⟨fun e => e.elim (fun eq => off (eq.symm ▸ ht))
        (fun old => (List.mem_cons.mp old).elim
          (fun eq => off (eq.symm ▸ (by decide : (93 : Cell) ∈ axis))) miss),
       fun e => off (supported _ e)⟩
    have keep := wing_any double supported ht len c hi miss
    rw [← put_on] at keep
    by_cases eq : h = i
    · subst h; exact keep.2.1
    exact restore _ _ _ _ (gap ne) free (Ne.symm eq) keep
  have off : j ∉ axis := by
    intro hit
    rcases cover j hit with e | e | e
    · exact steal e
    · exact legal.1 (by simp [On, e])
    · exact legal.2 (.inr e)
  have swap : Put (On (93 :: xs)) j = On (93 :: j :: xs) := by
    funext i
    simp [On, Put, or_left_comm]
  have keep := single (j :: xs) (by simp [len])
    (c.cons (fun e => legal.1 (by simp [On,e])) off) (swap ▸ now)
  rw [← swap, ← board] at keep
  by_cases taken : h = t
  · subst h; exact keep.2.1
  exact restore _ _ _ _ (gap taken)
    ⟨fun e => e.elim (Ne.symm steal) fresh.1, fresh.2⟩ (Ne.symm taken) keep

private theorem third (single : Single) (double : Double b t)
    (supported : ∀ j, b j → j ∈ axis) (ht : t ∈ axis)
    (cover : ∀ j ∈ axis, j = t ∨ j = 93 ∨ b j)
    (freeT : ¬ b t) (distinct : t ≠ 93) (board : Put b t = full)
    (len : xs.length = 2) (c : Clear xs) :
    Safe (On (93 :: xs)) b := by
  apply Safe.of_step (on_short (by simp [len]))
  right
  intro j legal
  rw [put_on]
  refine ⟨on_short (by simp [len]), ?_⟩
  by_cases e : j = t
  · subst j
    exact double_four double supported ht len c cover
  have off : j ∉ axis := by
    intro hit
    rcases cover j hit with e' | e' | e'
    · exact e e'
    · exact legal.1 (by simp [On,e'])
    · exact legal.2 e'
  have swap : On (j :: 93 :: xs) = On (93 :: j :: xs) := by
    funext i; simp [On,or_left_comm]
  rw [swap]
  exact four single double supported ht cover freeT distinct board (by simp [len])
    (c.cons (fun e => legal.1 (by simp [On,e])) off)

private theorem innerBase : base ∘ CubeMove.inner.act = base := by
  funext i
  have eq (i j : Cell) : CubeMove.inner.act i = j ↔ i = CubeMove.inner.act j :=
    ⟨fun e => by rw [← e, CubeMove.inner.symmetry.left], fun e => by rw [e, CubeMove.inner.symmetry.left]⟩
  simp only [Function.comp_apply, base, On, List.mem_cons, List.not_mem_nil, eq]; rfl

private theorem layerOther : other ∘ CubeMove.layers.act = other := by
  funext i
  have eq (i j : Cell) : CubeMove.layers.act i = j ↔ i = CubeMove.layers.act j :=
    ⟨fun e => by rw [← e, CubeMove.layers.symmetry.left], fun e => by rw [e, CubeMove.layers.symmetry.left]⟩
  simp only [Function.comp_apply, other, On, List.mem_cons, List.not_mem_nil, eq]
  exact propext or_left_comm

private theorem inside93 (cases : Cases)
    (len : xs.length = 2) (c : Clear xs) :
    Safe (On (93 :: xs)) base := by
  apply third cases.one cases.twoInner _ (by decide) _ _ (by decide) rfl len c
  · intro j h
    simp [base, On] at h
    rcases h with rfl | rfl | rfl <;> decide
  · unfold base On; decide
  · unfold base On; decide

private theorem inside (cases : Cases)
    (len : xs.length = 2) (c : Clear xs) (hi : i ∈ inner) :
    Safe (On (i :: xs)) base := by
  simp [inner] at hi
  rcases hi with rfl | rfl
  · obtain ⟨mapped, pulled⟩ := clear_map CubeMove.inner.symmetry (by decide +kernel) c
    have h := (inside93 cases (by simp [len]) mapped).relabel CubeMove.inner.symmetry
    have e : CubeMove.inner.act 31 = 93 := by decide +kernel
    rw [← put_on, ← e, ← CubeMove.inner.symmetry.put, pulled, put_on, innerBase] at h
    exact h
  · exact inside93 cases len c

private theorem corner (cases : Cases)
    (len : xs.length = 2) (c : Clear xs) :
    Safe (On (124 :: xs)) other := by
  obtain ⟨mapped, pulled⟩ := clear_map CubeMove.layers.symmetry (by decide +kernel) c
  have board : Put other 124 = full := by
    funext i
    simp [full,other,base,Put,On,or_comm,or_left_comm,or_assoc]
  have supp : ∀ j, other j → j ∈ axis := by
    intro j h
    simp [other,On] at h
    rcases h with rfl | rfl | rfl <;> decide
  have h := (third cases.one cases.mixed supp (by decide)
    (by unfold other On; decide) (by unfold other On; decide)
    (by decide) board (by simp [len]) mapped).relabel CubeMove.layers.symmetry
  have e : CubeMove.layers.act 124 = 93 := by decide +kernel
  rw [← put_on, ← e, ← CubeMove.layers.symmetry.put, pulled, put_on, layerOther] at h
  exact h

private theorem complete (cases : Cases)
    (len : xs.length = 4) (c : Clear xs) (old : Fourth xs h)
    (ne : 93 ≠ h) : Hold (On (93 :: xs)) full := by
  apply cases.one xs len c
  rw [← put_on]
  have free : Free (On xs) base 93 := ⟨c.2 93 (by decide),by unfold base On; decide⟩
  rcases old with gap | ⟨rfl,quiet⟩
  · exact quiet_four (xs := xs) (fun _ e => e) len (on_short (by omega)) gap 93
      ⟨free.1,fun e => e.elim ne free.2⟩
  · exact quiet 93 free

private theorem old_gap (g : Gap (On xs) base h) (ne : 93 ≠ h) :
    Gap (On (93 :: xs)) base h := by
  rw [← put_on]
  exact ⟨⟨fun e => e.elim (Ne.symm ne) g.1.1,g.1.2⟩,
    win_mono (fun _ e => Or.imp_right Or.inr e) g.2⟩

private theorem fifth (cases : Cases)
    (len : xs.length = 4) (c : Clear xs) (old : Fourth xs h)
    (ne : 93 ≠ h) : Answer (On (93 :: xs)) (Put base h) := by
  have defended := complete cases len c old ne
  by_cases taken : h = 31
  · subst h; exact defended.2.1
  have g := old.resolve_right (fun e => taken e.1)
  exact restore _ _ _ 31 (old_gap g ne)
    ⟨by simp [On,c.2 31 (by decide)],by unfold base On; decide⟩ (Ne.symm taken) defended

private theorem fifth31 (cases : Cases)
    (len : xs.length = 4) (c : Clear xs) (old : Fourth xs h)
    (ne : 31 ≠ h) : Answer (On (31 :: xs)) (Put base h) := by
  have g := old.resolve_right (fun e => ne e.1.symm)
  obtain ⟨mapped, pulled⟩ := clear_map CubeMove.inner.symmetry (by decide +kernel) c
  have iso := CubeMove.inner.symmetry
  have e : CubeMove.inner.act 31 = 93 := by decide +kernel
  have diff : 93 ≠ CubeMove.inner.act h := by
    intro eq
    rw [← e] at eq
    exact ne (by simpa only [iso.left] using congrArg CubeMove.inner.act eq)
  have trans : Gap (On (xs.map CubeMove.inner.act)) base (CubeMove.inner.act h) := by
    constructor
    · constructor
      · intro hit
        exact g.1.1 (by rw [← pulled]; exact hit)
      · intro hit
        exact g.1.2 (by rw [← innerBase]; exact hit)
    · apply (iso.win _).mp
      rw [← iso.put, pulled]
      exact g.2
  have a := answer_map iso (fifth cases (by simp [len]) mapped (.inl trans) diff)
  rw [← put_on, ← e, ← iso.put, pulled, put_on, ← iso.put, innerBase] at a
  exact a

private theorem sixth (cases : Cases)
    (len : xs.length = 4) (c : Clear xs) (g : Gap (On xs) base h)
    (out : h ∉ inner) (y : Cell) (free : Free (On xs) (Put base h) y) (off : y ∉ axis) :
    Answer (On (93 :: y :: xs)) (Put (Put base h) 31) := by
  have ne : 93 ≠ h := fun eq => out (eq ▸ (by decide : (93 : Cell) ∈ inner))
  have safe := (complete cases len c (.inl g) ne).2.2 h
    ⟨⟨(old_gap g ne).1.1,fun e => e.elim
        (fun eq => out (by simp [inner,eq])) g.1.2⟩,(old_gap g ne).2⟩
  have unfinished : ¬ Win (Put full h) := by
    have test : ∀ l ∈ lines, 93 ∈ l ∨ ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ ¬ full i ∧ ¬ full j := by
      unfold full Put base On
      decide +kernel
    rintro ⟨l,hl,fill⟩
    rcases test l hl with hit | ⟨i,hi,j,hj,diff,mi,mj⟩
    · exact (fill 93 hit).elim ne (by unfold full Put base On; decide)
    · exact diff (((fill i hi).resolve_right mi).trans ((fill j hj).resolve_right mj).symm)
  have move : Free (On (93 :: xs)) (Put full h) y := by
    refine ⟨fun e => (List.mem_cons.mp e).elim (fun eq => off (by simp [axis,eq])) free.1,?_⟩
    exact fun e => e.elim (fun eq => free.2 (.inl eq))
      (fun u => u.elim (fun eq => off (by simp [axis,eq])) (fun hit => free.2 (.inr hit)))
  have eq : Put (Put base h) 31 = Put full h := by
    funext j; exact propext or_left_comm
  have swap : On (93 :: y :: xs) = Put (On (93 :: xs)) y := by
    funext j; simp [On,Put,or_left_comm]
  rw [eq,swap]
  exact (safe.step unfinished move).2

theorem asEnterCases (cases : Cases) : EnterCases := by
  refine ⟨fun _ => corner cases,fun _ len c _ => inside cases len c,?_,?_,?_⟩
  · intro us len c j hj
    cases us with
    | nil => contradiction
    | cons x us =>
      have cc : Clear us := ⟨(List.nodup_cons.mp c.1).2,
        fun p hp hit => c.2 p hp (List.mem_cons_of_mem x hit)⟩
      have safe := inside cases (xs := us) (by simp at len; exact len) cc hj
      have legal : Free (On (j :: us)) base x := by
        refine ⟨fun e => (List.mem_cons.mp e).elim ?_ (List.nodup_cons.mp c.1).1,?_⟩
        · intro e
          subst x
          exact c.2 j (by simp [inner] at hj; rcases hj with rfl|rfl <;> decide) List.mem_cons_self
        · intro e
          exact c.2 x (by simp [base,On] at e; rcases e with rfl|rfl|rfl <;> decide) List.mem_cons_self
      have swap : On (j :: x :: us) = Put (On (j :: us)) x := by
        funext p; simp [On, Put, or_left_comm]
      rw [swap]
      exact (safe.step (on_short (by decide)) legal).2
  · intro us len c j old k hk diff
    simp [inner] at hk
    rcases hk with rfl | rfl
    · exact fifth31 cases len c old diff
    · exact fifth cases len c old diff
  · exact fun _ len c _ => sixth cases len c

theorem defended (cases : Cases) : OutsideDefense :=
  outside_of_enter (asEnterCases cases)

end Cube5.Outside


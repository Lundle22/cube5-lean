import Cube5.AxisNextOutside

namespace Cube5.FamilyOpen

open Enter Outside AxisNext Delay

/-!
Take a corner and then an inner cell instead of the two corners on
the chosen diagonal. This guarantees that even a double X occupation
of the diagonal is mixed. Only two reference defenses are required.
-/

structure Plans : Prop where
  one : QuietStart [93] full
  mixed : QuietStart [124,93] (Put other 33)

/-- Choose a reply separately for each X4 set. Requiring the reply to be
    quiet for either owner lets O delay that choice if a block came first. -/
def Flexible (a b : Marks) : Prop :=
  ∃ i, Free a b i ∧ Quiet (Put a i) b ∧ Quiet (Put b i) a ∧ Safe a (Put b i)

def Choices (b : Marks) (t : Cell) : Prop :=
  ∀ xs : List Cell, xs.length = 2 → Clear xs → Flexible (On (t :: 93 :: xs)) b

theorem Flexible.answer {a b : Marks} (plan : Flexible a b) : Answer a b := by
  obtain ⟨i,legal,_,_,safe⟩ := plan
  exact .inr ⟨i,legal,safe⟩

private structure Holds : Prop where
  one : Single
  mixed : Double other 124 ∨ Choices other 124

private theorem quiet_erase {xs : List Cell} {b : Marks} (nd : xs.Nodup)
    (clear : ¬ Win (On xs)) (calm : Quiet (On xs) b) (y : Cell) :
    Quiet (On (xs.erase y)) b := by
  intro p hp wp
  by_cases old : p ∈ xs
  · apply clear
    apply win_mono _ wp
    rintro i (e | m)
    · exact e.symm ▸ old
    · exact (nd.mem_erase_iff.mp m).2
  · exact calm p ⟨old,hp.2⟩
      (win_mono (fun _ m => m.imp_right (fun i => (nd.mem_erase_iff.mp i).2)) wp)

private theorem find_quiet {xs fix : List Cell} {b : Marks}
    (nd : xs.Nodup) (len : xs.length = 5) (size : fix.length ≤ 3)
    (apart : ∀ i ∈ xs, ¬ b i) (clear : ¬ Win (On xs)) :
    ∃ y, y ∈ xs ∧ y ∉ fix ∧ Free (On (xs.erase y)) b y ∧
      Quiet (On (xs.erase y)) b ∧ Put (On (xs.erase y)) y = On xs := by
  by_cases hit : ∃ h, Gap (On xs) b h
  · obtain ⟨h,g⟩ := hit
    exact predecessor nd (by omega) size apart clear g
  have calm : Quiet (On xs) b := fun p hp wp => hit ⟨p,hp,wp⟩
  obtain ⟨y,member,diff⟩ : ∃ y ∈ xs, y ∉ fix := by
    apply Classical.byContradiction
    intro no
    have small := cover_length (xs := fix) nd
      (fun y hy => Classical.byContradiction (fun e => no ⟨y,hy,e⟩))
    omega
  refine ⟨y,member,diff,⟨fun m => (nd.mem_erase_iff.mp m).1 rfl, apart y member⟩,
    quiet_erase nd clear calm y, ?_⟩
  funext i
  apply propext
  constructor
  · rintro (rfl | old)
    · exact member
    · exact (nd.mem_erase_iff.mp old).2
  · intro hi
    by_cases eq : i = y
    · exact Or.inl eq
    · exact Or.inr (nd.mem_erase_iff.mpr ⟨eq,hi⟩)

private theorem advance {xs fix : List Cell} {b : Marks}
    (start : QuietStart fix b) (small : fix.length ≤ 3) (protectedO : Quiet b (On fix))
    (noWin : ¬ Win b) (len : xs.length = 5) (nd : xs.Nodup) (support : fix ⊆ xs)
    (apart : ∀ i ∈ xs, ¬ b i) (clear : ¬ Win (On xs)) : Hold (On xs) b := by
  obtain ⟨y,member,diff,legal,quiet,same⟩ := find_quiet nd len small apart clear
  have keep : fix ⊆ xs.erase y := by
    intro i hi
    exact nd.mem_erase_iff.mpr ⟨fun e => diff (e ▸ hi),support hi⟩
  have before := start (xs.erase y) (by rw [List.length_erase_of_mem member, len])
    (nd.erase y) keep (fun i hi => apart i (List.mem_of_mem_erase hi)) quiet
  have answer := (before.step noWin legal).2
  rw [same] at answer
  refine ⟨clear,answer,fun _ gap => forced gap ?_ answer⟩
  intro q fq
  exact protectedO q ⟨fq.2,fun e => fq.1 (support e)⟩

private theorem no_pair_win {xs : List Cell} {t : Cell}
    (len : xs.length = 3) (c : Clear xs) (either : t = 31 ∨ t = 124) :
    ¬ Win (On (t :: 93 :: xs)) := by
  rintro ⟨l,hl,fill⟩
  have all (p : Cell) (hp : p ∈ t :: 93 :: xs) : p ∈ l := by
    by_cases inside : p ∈ l
    · exact inside
    have shorter : l.length ≤ ((t :: 93 :: xs).erase p).length := by
      apply cover_length (line_cells _ hl).2
      intro k hk
      exact (List.mem_erase_of_ne (fun e : k = p => inside (e ▸ hk))).mpr (fill k hk)
    rw [List.length_erase_of_mem hp, (line_cells _ hl).1] at shorter
    simp [len] at shorter
  have test : ∀ r ∈ lines, 93 ∈ r → t ∈ r → 0 ∈ r := by
    rcases either with rfl | rfl <;> decide +kernel
  have impossible := fill 0 (test l hl (all 93 (by simp)) (all t (by simp)))
  rcases either with rfl | rfl <;> simp [On,c.2 0 (by decide)] at impossible

private theorem doubles {b : Marks} {t : Cell}
    (start : QuietStart [t,93] (Put b 33))
    (values : t = 31 ∨ t = 124) (protectedO : Quiet (Put b 33) (On [t,93]))
    (noWin : ¬ Win (Put b 33)) (apart : ∀ i, b i → i ∈ axis)
    (free : ¬ Put b 33 t ∧ ¬ Put b 33 93) : Double b t := by
  intro xs len c miss
  have outside : t ∉ xs := c.2 t (by rcases values with rfl | rfl <;> decide)
  have diff : t ≠ 93 := by rcases values with rfl | rfl <;> decide
  have nd : (t :: 93 :: xs).Nodup := by
    simp [diff,outside,c.1,c.2 93 (by decide)]
  refine advance start (by simp) protectedO noWin (by simp [len]) nd ?_ ?_
    (no_pair_win len c values)
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
    exact hi.imp_right Or.inl
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | old
    · exact free.1
    rcases List.mem_cons.mp old with rfl | hx
    · exact free.2
    exact fun e => e.elim (fun eq => miss (eq ▸ hx)) (fun z => c.2 i (apart i z) hx)

private theorem first (one : QuietStart [93] full) : Single := by
  · intro xs len c clear
    have blocked : Quiet full (On [93]) := by
      unfold full base
      rw [put_on]
      exact Certificate.protected_quiet (by decide +kernel)
    have no : ¬ Win full := by unfold full base; rw [put_on]; exact on_short (by decide)
    have nd := List.nodup_cons.mpr (And.intro (c.2 93 (by decide)) c.1)
    refine advance one (by decide) blocked no (by simp [len]) nd ?_ ?_ clear
    · intro i hi
      simp at hi
      simp [hi]
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hit
      · unfold full Put base On; decide
      intro b
      apply c.2 i _ hit
      simp [full,base,Put,On] at b
      rcases b with rfl | rfl | rfl | rfl <;> decide

private theorem holds (cases : Plans) : Holds := by
  refine ⟨first cases.one, .inl ?_⟩
  · apply doubles cases.mixed (Or.inr rfl)
    · unfold other
      rw [put_on]
      exact Certificate.protected_quiet (by decide +kernel)
    · unfold other; rw [put_on]; exact on_short (by decide)
    · intro i e
      simp [other,On] at e
      rcases e with rfl | rfl | rfl <;> decide
    · unfold Put other On; decide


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

/-- Reversing an X move survives a forced O block. The one prohibited
    X move would take our planned response. It is excluded by quietness. -/
theorem Flexible.delayed {y : Cell} (plan : Flexible a b) (legal : Free a b y)
    (gap : Gap (Put a y) b h) : Answer (Put a y) (Put b h) := by
  obtain ⟨i,free,quiet,pass,safe⟩ := plan
  have diff : y ≠ i := by
    intro e
    subst y
    exact quiet h gap.1 gap.2
  have now : Free a (Put b i) y := ⟨legal.1,fun e => e.elim diff legal.2⟩
  have unfilled : ¬ Win (Put b i) :=
    fun w => pass y ⟨now.2,now.1⟩ (win_mono (fun _ e => Or.inr e) w)
  have keep := safe.step unfilled now
  by_cases same : h = i
  · subst h
    exact keep.2
  apply restore _ _ _ _ gap ⟨fun e => e.elim (Ne.symm diff) free.1, free.2⟩ (Ne.symm same)
  refine ⟨keep.1,keep.2,fun _ g => forced g ?_ keep.2⟩
  intro q fq
  exact pass q ⟨fq.2,fun e => fq.1 (.inr e)⟩

private theorem stolen {y : Cell} (plan : Flexible (On (t :: 93 :: xs)) b)
    (c : Clear (y :: xs)) (ht : t ∈ axis)
    (gap : Gap (Put (On (93 :: y :: xs)) t) b h) (supported : ∀ j, b j → j ∈ axis) :
    Answer (Put (On (93 :: y :: xs)) t) (Put b h) := by
  have away (hit : y ∈ axis) := c.2 y hit List.mem_cons_self
  have legal : Free (On (t :: 93 :: xs)) b y := by
    refine ⟨?_,fun e => away (supported y e)⟩
    simp only [On,List.mem_cons,not_or]
    exact ⟨fun e => away (e.symm ▸ ht),fun e => away (by simp [axis,e]),(List.nodup_cons.mp c.1).1⟩
  have perm : Put (On (93 :: y :: xs)) t = Put (On (t :: 93 :: xs)) y := by
    funext j
    simp [Put, On, or_assoc, or_comm, or_left_comm]
  rw [perm] at gap ⊢
  exact plan.delayed legal gap

private theorem four (single : Single) (double : Double b t ∨ Flexible (On (t :: 93 :: xs.tail)) b)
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
    rcases Or.symm double with flex | double
    · cases xs with
      | nil => contradiction
      | cons x tail => exact stolen flex c ht (gap ne) supported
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

private theorem third (single : Single) (double : Double b t ∨ Flexible (On (t :: 93 :: xs)) b)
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
    rcases double with old | flex
    · exact double_four old supported ht len c cover
    · exact flex.answer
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

private theorem layerOther : other ∘ CubeMove.layers.act = other := by
  funext i
  have eq (i j : Cell) : CubeMove.layers.act i = j ↔ i = CubeMove.layers.act j :=
    ⟨fun e => by rw [← e, CubeMove.layers.symmetry.left], fun e => by rw [e, CubeMove.layers.symmetry.left]⟩
  simp only [Function.comp_apply, other, On, List.mem_cons, List.not_mem_nil, eq]
  exact propext or_left_comm

private theorem reference : Put other 124 = full := by
  funext i
  simp [full,other,base,Put,On,or_comm,or_left_comm,or_assoc]

private abbrev Branch (xs : List Cell) :=
  Double other 124 ∨ Flexible (On (124 :: 93 :: xs)) other

private structure Local (xs : List Cell) : Prop where
  one : Single
  base : Branch xs
  corner : Branch (xs.map CubeMove.layers.act)
  inner : Branch (xs.map CubeMove.inner.act)

private theorem inner93 (one : Single) (branch : Branch xs)
    (len : xs.length = 2) (c : Clear xs) :
    Safe (On (93 :: xs)) other := by
  apply third one branch _ (by decide) _ _ (by decide) reference len c
  · intro j h
    simp [other, On] at h
    rcases h with rfl | rfl | rfl <;> decide
  · unfold other On; decide
  · unfold other On; decide

private theorem corner (cases : Local xs)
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
  have h := (third cases.one cases.corner supp (by decide)
    (by unfold other On; decide) (by unfold other On; decide)
    (by decide) board (by simp [len]) mapped).relabel CubeMove.layers.symmetry
  have e : CubeMove.layers.act 124 = 93 := by decide +kernel
  rw [← put_on, ← e, ← CubeMove.layers.symmetry.put, pulled, put_on, layerOther] at h
  exact h

private abbrev ends : List Cell := [124,93]
private abbrev occupied : Marks := Put other 124
private def Step (xs : List Cell) (h : Cell) : Prop :=
  Gap (On xs) other h ∨ (h = 124 ∧ Quiet (On xs) other)

private theorem complete (one : Single)
    (len : xs.length = 4) (c : Clear xs) (old : Step xs h)
    (ne : 93 ≠ h) : Hold (On (93 :: xs)) occupied := by
  rw [show occupied = full from reference]
  apply one xs len c
  rw [← put_on]
  have free : Free (On xs) other 93 := ⟨c.2 93 (by decide),by unfold other On; decide⟩
  rcases old with gap | ⟨rfl,quiet⟩
  · exact quiet_four (xs := xs) (fun _ e => e) len (on_short (by omega)) gap 93
      ⟨free.1,fun e => e.elim ne free.2⟩
  · exact quiet 93 free

private theorem old_gap (g : Gap (On xs) other h) (ne : 93 ≠ h) :
    Gap (On (93 :: xs)) other h := by
  rw [← put_on]
  exact ⟨⟨fun e => e.elim (Ne.symm ne) g.1.1,g.1.2⟩,
    win_mono (fun _ e => Or.imp_right Or.inr e) g.2⟩

private theorem fifth (one : Single)
    (len : xs.length = 4) (c : Clear xs) (old : Step xs h)
    (ne : 93 ≠ h) : Answer (On (93 :: xs)) (Put other h) := by
  have defended := complete one len c old ne
  by_cases taken : h = 124
  · subst h; exact defended.2.1
  have g := old.resolve_right (fun e => taken e.1)
  exact restore _ _ _ 124 (old_gap g ne)
    ⟨by simp [On,c.2 124 (by decide)],by unfold other On; decide⟩ (Ne.symm taken) defended

private theorem fifth124 (one : Single)
    (len : xs.length = 4) (c : Clear xs) (old : Step xs h)
    (ne : 124 ≠ h) : Answer (On (124 :: xs)) (Put other h) := by
  have g := old.resolve_right (fun e => ne e.1.symm)
  obtain ⟨mapped, pulled⟩ := clear_map CubeMove.layers.symmetry (by decide +kernel) c
  have iso := CubeMove.layers.symmetry
  have e : CubeMove.layers.act 124 = 93 := by decide +kernel
  have diff : 93 ≠ CubeMove.layers.act h := by
    intro eq
    rw [← e] at eq
    exact ne (by simpa only [iso.left] using congrArg CubeMove.layers.act eq)
  have trans : Gap (On (xs.map CubeMove.layers.act)) other (CubeMove.layers.act h) := by
    constructor
    · constructor
      · intro hit
        exact g.1.1 (by rw [← pulled]; exact hit)
      · intro hit
        exact g.1.2 (by rw [← layerOther]; exact hit)
    · apply (iso.win _).mp
      rw [← iso.put, pulled]
      exact g.2
  have a := answer_map iso (fifth one (by simp [len]) mapped (.inl trans) diff)
  rw [← put_on, ← e, ← iso.put, pulled, put_on, ← iso.put, layerOther] at a
  exact a

private theorem sixth (one : Single)
    (len : xs.length = 4) (c : Clear xs) (g : Gap (On xs) other h)
    (out : h ∉ ends) (y : Cell) (free : Free (On xs) (Put other h) y) (off : y ∉ axis) :
    Answer (On (93 :: y :: xs)) (Put (Put other h) 124) := by
  have ne : 93 ≠ h := fun eq => out (eq ▸ (by decide : (93 : Cell) ∈ ends))
  have safe := (complete one len c (.inl g) ne).2.2 h
    ⟨⟨(old_gap g ne).1.1,fun e => e.elim
        (fun eq => out (by simp [ends,eq])) g.1.2⟩,(old_gap g ne).2⟩
  have unfinished : ¬ Win (Put occupied h) := by
    have test : ∀ l ∈ lines, 93 ∈ l ∨ ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ ¬ occupied i ∧ ¬ occupied j := by
      unfold occupied Put other On
      decide +kernel
    rintro ⟨l,hl,fill⟩
    rcases test l hl with hit | ⟨i,hi,j,hj,diff,mi,mj⟩
    · exact (fill 93 hit).elim ne (by unfold occupied Put other On; decide)
    · exact diff (((fill i hi).resolve_right mi).trans ((fill j hj).resolve_right mj).symm)
  have move : Free (On (93 :: xs)) (Put occupied h) y := by
    refine ⟨fun e => (List.mem_cons.mp e).elim (fun eq => off (by simp [axis,eq])) free.1,?_⟩
    exact fun e => e.elim (fun eq => free.2 (.inl eq))
      (fun u => u.elim (fun eq => off (by simp [axis,eq])) (fun hit => free.2 (.inr hit)))
  have eq : Put (Put other h) 124 = Put occupied h := by
    funext j; exact propext or_left_comm
  have swap : On (93 :: y :: xs) = Put (On (93 :: xs)) y := by
    funext j; simp [On,Put,or_left_comm]
  rw [eq,swap]
  exact (safe.step unfinished move).2


variable {y : Cell}

private theorem away_axis {k : Cell} (outside : ¬ other k) (away : k ∉ ends) : k ∉ axis := by
  simp only [other, On, ends, axis, List.mem_cons, List.not_mem_nil, or_false, not_or] at outside away ⊢
  exact ⟨outside.2.1, outside.1, outside.2.2, away.2, away.1⟩

private theorem early (cases : Local xs) (len : xs.length=2) (c : Clear xs) (hi : i ∈ ends) :
    Safe (On (i::xs)) other := by
  simp [ends] at hi
  rcases hi with rfl | rfl
  · exact corner cases len c
  · exact inner93 cases.one cases.base len c

private theorem from_third (cases : Local xs.tail) (len : xs.length = 3) (c : Clear xs)
    (hi : i ∈ ends) : Answer (On (i::xs)) other := by
  cases xs with
  | nil => contradiction
  | cons x us =>
    have cc : Clear us := ⟨(List.nodup_cons.mp c.1).2,
      fun p hp hit => c.2 p hp (List.mem_cons_of_mem x hit)⟩
    have safe := early cases (xs := us) (by simp at len; exact len) cc hi
    have legal : Free (On (i :: us)) other x := by
      refine ⟨fun e => (List.mem_cons.mp e).elim ?_ (List.nodup_cons.mp c.1).1,?_⟩
      · intro e
        subst x
        exact c.2 i (by simp [ends] at hi; rcases hi with rfl|rfl <;> decide) List.mem_cons_self
      · intro e
        exact c.2 x (by simp [other,On] at e; rcases e with rfl|rfl|rfl <;> decide) List.mem_cons_self
    have swap : On (i :: x :: us) = Put (On (i :: us)) x := by
      funext p; simp [On, Put, or_left_comm]
    rw [swap]
    exact (safe.step (on_short (by decide)) legal).2

private theorem after_forced (len : xs.length = 4) (gap : Gap (On xs) other h)
    (legal : Free (On xs) (Put other h) y) (clear : ¬ Win (Put (On xs) y)) :
    Quiet (Put (On xs) y) (Put other h) := by
  intro q hq win
  have old : Win (Put (Put (On xs) y) h) :=
    win_mono (fun _ hit => Or.imp_right Or.inr hit) gap.2
  have empty : ¬ Put (On xs) y h :=
    fun e => e.elim (fun eq => legal.2 (.inl eq.symm)) gap.1.1
  have size : (y :: xs).length ≤ 6 := by simp [len]
  have covers := put_cover (a := On xs) (xs := xs) (fun _ hi => hi) y
  exact hq.2 (.inl (gap_unique covers size hq.1 empty win old clear))

private theorem fourth_move (len : xs.length = 4) (c : Clear xs) :
    ∃ q, Free (On xs) other q ∧ Step xs q ∧ Quiet (On xs) (Put other q) := by
  by_cases danger : ∃ q, Gap (On xs) other q
  · obtain ⟨q, g⟩ := danger
    refine ⟨q, g.1, .inl g, ?_⟩
    intro i hi win
    have bound : xs.length ≤ 6 := by omega
    have safe := on_short (xs := xs) (by omega)
    exact hi.2 (.inl (gap_unique (fun _ e => e) bound hi.1 g.1.1 win g.2 safe))
  · have quiet : Quiet (On xs) other := fun i hi win => danger ⟨i, hi, win⟩
    refine ⟨124, ⟨c.2 124 (by decide), by unfold other On; decide⟩, .inr ⟨rfl, quiet⟩, ?_⟩
    exact fun i hi => quiet i ⟨hi.1, fun e => hi.2 (.inr e)⟩

private theorem finishNow {a b : Marks} {q : Cell} (clear : ¬ Win a)
    (free : Free a b q) (won : Win (Put b q)) : Answer a b :=
  .inr ⟨q, free, Safe.of_step clear (.inl won)⟩

private theorem win93 : Win (Put (Put other 124) 93) := by
  unfold Win Put other On
  decide +kernel

private theorem win124 : Win (Put (Put other 93) 124) := by
  unfold Win Put other On
  decide +kernel

private theorem finish_fifth (c : Clear xs) (away : y ∉ ends)
    (inside : h ∈ ends) (clear : ¬ Win (Put (On xs) y)) :
    Answer (Put (On xs) y) (Put other h) := by
  have free (i : Cell) (hi : i ∈ ends) (onLine : i ∈ axis) : ¬ Put (On xs) y i :=
    fun e => e.elim (fun eq => away (eq ▸ hi)) (c.2 i onLine)
  simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl
  · exact finishNow clear ⟨free 93 (by decide) (by decide), by unfold Put other On; decide⟩ win93
  · exact finishNow clear ⟨free 124 (by decide) (by decide), by unfold Put other On; decide⟩ win124

-- O4 blocked off the diagonal. No new X threat can interrupt O5 = 124.
private theorem after_block (one : Single) (len : xs.length = 4) (c : Clear xs)
    (g : Gap (On xs) other h) (out : h ∉ ends)
    (legal : Free (On xs) (Put other h) y) (off : y ∉ axis)
    (clear : ¬ Win (Put (On xs) y)) :
    Answer (Put (On xs) y) (Put other h) := by
  have fresh (i : Cell) (hi : i ∈ axis) : ¬ Put (On xs) y i :=
    fun e => e.elim (fun eq => off (eq ▸ hi)) (c.2 i hi)
  have unused (i : Cell) (hi : i ∈ ends) (old : ¬ other i) : ¬ Put other h i :=
    fun e => e.elim (fun eq => out (eq ▸ hi)) old
  refine .inr ⟨124, ⟨fresh 124 (by decide), unused 124 (by decide) (by unfold other On; decide)⟩,
    Safe.of_step clear (.inr ?_)⟩
  intro z hz
  have now := after_forced len g legal clear z ⟨hz.1, fun e => hz.2 (.inr e)⟩
  refine ⟨now, ?_⟩
  by_cases block : z = 93
  · subst z
    rw [put_on, put_on]
    exact sixth one len c g out y legal off
  · have gap : Free (Put (Put (On xs) y) z) (Put (Put other h) 124) 93 := by
      refine ⟨fun e => e.elim (Ne.symm block) (fresh 93 (by decide)), ?_⟩
      exact fun e => e.elim (by decide) (unused 93 (by decide) (by unfold other On; decide))
    have finish : Win (Put (Put (Put other h) 124) 93) :=
      win_mono (fun _ e => Or.imp_right (Or.imp_right Or.inr) e) win93
    exact finishNow now gap finish

private theorem fourth_answer (one : Single) (len : xs.length = 4) (c : Clear xs) :
    Answer (On xs) other := by
  obtain ⟨h, free, choice, quiet⟩ := fourth_move len c
  refine .inr ⟨h, free, Safe.of_step (on_short (by omega)) (.inr ?_)⟩
  intro y legal
  have clear := quiet y legal
  refine ⟨clear, ?_⟩
  by_cases hit : y ∈ ends
  · rw [put_on]
    simp [ends] at hit
    rcases hit with rfl | rfl
    · exact fifth124 one len c choice (fun e => legal.2 (.inl e))
    · exact fifth one len c choice (fun e => legal.2 (.inl e))
  by_cases inside : h ∈ ends
  · exact finish_fifth c hit inside clear
  have g : Gap (On xs) other h := by
    rcases choice with g | ⟨rfl, _⟩
    · exact g
    · exact False.elim (inside (by decide))
  exact after_block one len c g inside legal (away_axis (fun e => legal.2 (.inr e)) hit) clear

private theorem third_safe (cases : Local xs.tail) (len : xs.length = 3) (c : Clear xs) :
    Safe (On xs) other := by
  apply Safe.of_step (on_short (by omega))
  right
  intro i legal
  rw [put_on]
  have four : (i :: xs).length = 4 := by simp [len]
  refine ⟨on_short (by omega), ?_⟩
  by_cases hit : i ∈ ends
  · exact from_third cases len c hit
  exact fourth_answer cases.one four (c.cons legal.1 (away_axis legal.2 hit))


private theorem switched (cases : Local xs) (len : xs.length = 2) (c : Clear xs) :
    Safe (On (31 :: xs)) (On [93,0,62]) := by
  obtain ⟨mapped,pulled⟩ := clear_map CubeMove.inner.symmetry (by decide +kernel) c
  have h := (inner93 cases.one cases.inner (by simp [len]) mapped).relabel CubeMove.inner.symmetry
  have e : CubeMove.inner.act 31 = 93 := by decide +kernel
  have fixed : other ∘ CubeMove.inner.act = On [93,0,62] := by
    funext j
    have eq (a b : Cell) : CubeMove.inner.act a = b ↔ a = CubeMove.inner.act b :=
      ⟨fun ee => by rw [← ee, CubeMove.inner.symmetry.left], fun ee => by rw [ee, CubeMove.inner.symmetry.left]⟩
    simp only [Function.comp_apply, other, On, List.mem_cons, List.not_mem_nil,eq]
    rfl
  rw [← put_on, ← e, ← CubeMove.inner.symmetry.put, pulled, put_on, fixed] at h
  exact h

private theorem play {p x : Cell} (cases : Local [x,p])
    (ne : x ≠ p) (hp : p ∉ axis) (hx : x ∉ axis) :
    Safe (On [x,p]) (On [0,62]) := by

  have c : Clear [x,p] :=
    Clear.cons (Clear.cons (xs := []) ⟨by simp, by simp⟩ (by simp) hp)
      (by simpa using ne) hx
  apply short_step (by simp)
  intro i fresh legal
  by_cases taken : i = 31
  · subst i
    refine ⟨93, ?_, by decide, switched cases rfl c⟩
    exact fun hit => (List.mem_cons.mp hit).elim (by decide) (c.2 93 (by decide))
  refine ⟨31, ?_, by decide, ?_⟩
  · exact fun hit => (List.mem_cons.mp hit).elim (Ne.symm taken) (c.2 31 (by decide))
  by_cases hit : i ∈ ends
  · exact early cases rfl c hit
  have outside : ¬ other i := fun e => (List.mem_cons.mp e).elim taken legal
  exact third_safe cases rfl (c.cons fresh (away_axis outside hit))

/-- Only the first two off-axis X marks need mixed defenses. The third
    case accounts for a switch forced when X takes O's preferred cell. -/
theorem playPair (one : QuietStart [93] full) {x p : Cell}
    (ne : x ≠ p) (hp : p ∉ axis) (hx : x ∉ axis)
    (base : Flexible (On [124,93,x,p]) other)
    (corner : Flexible (On [124,93,CubeMove.layers.act x,CubeMove.layers.act p]) other)
    (inner : Flexible (On [124,93,CubeMove.inner.act x,CubeMove.inner.act p]) other) :
    Safe (On [x,p]) (On [0,62]) :=
  play ⟨first one, .inr base, .inr corner, .inr inner⟩ ne hp hx

private theorem align (cases : Holds) : OutsideAligned := by
  intro p x ne hp hx
  have c : Clear [x,p] :=
    Clear.cons (Clear.cons (xs := []) ⟨by simp, by simp⟩ (by simp) hp)
      (by simpa using ne) hx
  have make {ys : List Cell} (len : ys.length = 2) (cc : Clear ys) : Branch ys :=
    cases.mixed.imp_right (fun h => h ys len cc)
  exact play ⟨cases.one, make rfl c,
    make rfl (clear_map CubeMove.layers.symmetry (by decide +kernel) c).1,
    make rfl (clear_map CubeMove.inner.symmetry (by decide +kernel) c).1⟩ ne hp hx

theorem flexible (one : QuietStart [93] full) (mixed : Choices other 124) :
    OutsideDefense := outside_of_aligned (align ⟨first one, .inr mixed⟩)

theorem aligned (plans : Plans) : OutsideAligned := align (holds plans)

theorem defended (plans : Plans) : OutsideDefense := outside_of_aligned (aligned plans)
end Cube5.FamilyOpen



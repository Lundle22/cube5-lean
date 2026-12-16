import Cube5.SPushCutBase

noncomputable section

namespace Cube5.SPushCut
open Packed Network Network.Pairs Delay Outside QuadMask EAttack TriGrid

variable {m n : Nat} {p q x y r u : Cell}

private theorem burst_spec (v k i j : Nat) (size : i < 128) (limit : k ≤ 7) (low : j < 128) :
    (burst v k).testBit (128*i+j) = true ↔
      j < 2^k ∧ v.testBit (128*i) = true := by
  induction k generalizing i j with
  | zero =>
    rw [burst,Nat.testBit_and,Bool.and_eq_true]
    rw [tile_spec _ _ _ _ _ low size]
    have bit : (1 : Nat).testBit j = decide (0 = j) := by
      simpa only [Nat.pow_zero] using (Nat.testBit_two_pow : (2^0 : Nat).testBit j = decide (0 = j))
    rw [bit,decide_eq_true_eq]
    by_cases eq : j = 0
    · simp [eq]
    simp [Ne.symm eq,Nat.not_lt.mpr (Nat.pos_of_ne_zero eq)]
  | succ k ih =>
    rw [burst,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,ih i j size (by omega) low,Nat.pow_succ]
    have pos := Nat.two_pow_pos k
    by_cases h : 2^k ≤ j
    · have le : 2^k ≤ 128*i+j := by omega
      have sub : 128*i+j-2^k = 128*i+(j-2^k) := by omega
      rw [sub,ih i _ size (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le j (2^k)) low)]
      simp only [le,true_and,Nat.not_lt.mpr h,false_and,false_or]
      rw [show j - 2^k < 2^k ↔ j < 2^k * 2 by omega]
    · have gone : ¬ (2^k ≤ 128*i+j ∧ (burst v k).testBit (128*i+j-2^k) = true) := by
        rintro ⟨le,hit⟩
        have bound : 2^k ≤ 64 := Nat.pow_le_pow_right (by decide) (by omega : k ≤ 6)
        have eq : 128*i+j-2^k = 128*(i-1)+(128+j-2^k) := by omega
        rw [eq,ih _ _ (by omega) (by omega) (by omega : 128+j-2^k < 128)] at hit
        omega
      simp [gone,show j < 2^k by omega,show j < 2^k*2 by omega]


private theorem both_spec :
    (both m p).testBit (atPair r u) = true ↔
      m.testBit (atPair r p) = true ∧ m.testBit (atPair p u) = true := by
  have sz : r.val < 128 := by omega
  have lo : u.val < 128 := by omega
  rw [both,Nat.testBit_and,Bool.and_eq_true,atPair,burst_spec _ _ _ _ sz (by decide) lo,
    tile_spec _ _ _ _ _ lo sz,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  simp [atPair,lo,Nat.add_comm]



theorem slice_iff : (slice m p q).testBit (atPair r u) = true ↔
    m.testBit (atPair p q) = true ∧ m.testBit (atPair r u) = true ∧
    m.testBit (atPair r p) = true ∧ m.testBit (atPair p u) = true ∧
    m.testBit (atPair r q) = true ∧ m.testBit (atPair q u) = true := by
    unfold slice
    split
    · rename_i yes
      rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,both_spec,both_spec]
      simp [yes,and_assoc]
    · rename_i no
      simp [no]

theorem four_of_grid {bs : List (List Cell)}
    (ok : (slice (grid bs) p q).testBit (atPair r u) = true) : EAttack.Four bs p q r u := by
  obtain ⟨pq,ru,pr,pu,qr,qu⟩ := slice_iff.mp ok
  obtain ⟨a,b,c⟩ := inside pq
  obtain ⟨d,e,f⟩ := inside ru
  refine ⟨⟨a,b,d,?_⟩,e,?_⟩
  · intro g h
    exact ⟨fun hp => ⟨c g h hp,fun hr => (inside pr).2.2 g h hr hp⟩,fun hq hr => (inside qr).2.2 g h hr hq⟩
  · intro g h hu
    exact ⟨fun hp => (inside pu).2.2 g h hp hu,
      fun hq => (inside qu).2.2 g h hq hu,fun hr => f g h hr hu⟩

def shifted (t : Move) (bs : SPush.Recipe) := bs.map (List.map t.g)

theorem fromForest {bs : SPush.Recipe} (held : SPush.Works bs) (clear : 93 ∉ bs.flatten)
        (t : Move) (x y : Cell) : OpenPair x y (slice (grid (shifted t bs)) x y) := by
    intro r u hit _
    have h := four_of_grid hit
    have notUsed (b : List Cell) (hb : b ∈ shifted t bs) : ∀ i ∈ b, i ∉ ([93] : List Cell) := by
        obtain ⟨b,m,rfl⟩ := List.mem_map.mp hb
        intro i hi eq
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
        have je : j = 93 := by
            simpa only [t.iso.right,t.same] using congrArg t.f (List.mem_singleton.mp eq)
        exact clear (List.mem_flatten.mpr ⟨b,m,je ▸ hj⟩)
    let ds := [u,r,y,x]
    have occurs (i : Cell) (hi : i ∈ ds) : i ∈ (shifted t bs).flatten := by
        simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact h.2.1
        · exact h.1.2.2.1
        · exact h.1.2.1
        exact h.1.1
    have belongs : SPush.FitsBoard [93] bs (ds.map t.f ++ [93]) := by
        constructor
        · intro i hi
          rcases List.mem_append.mp hi with m | m
          · obtain ⟨j,mem,rfl⟩ := List.mem_map.mp m
            obtain ⟨b,hb,hj⟩ := List.mem_flatten.mp (occurs j mem)
            obtain ⟨b,mb,rfl⟩ := List.mem_map.mp hb
            obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
            exact .inl (List.mem_flatten.mpr ⟨b,mb,by rwa [t.iso.right]⟩)
          exact .inr m
        · intro b hb
          have mapped : b.map t.g ∈ shifted t bs := List.mem_map_of_mem hb
          obtain ⟨j,one⟩ := h.thin mapped (notUsed _ mapped)
          refine ⟨t.f j,?_⟩
          intro i hi entry
          change marks (ds.map t.f) i at entry
          have shiftedEntry : marks ds (t.g i) := by rw [← t.map ds]; simpa only [Function.comp_apply,t.iso.right]
          have eq := one (t.g i) (List.mem_map_of_mem hi) shiftedEntry
          simpa only [t.iso.right] using congrArg t.f eq
    obtain ⟨z,fresh,away,safe⟩ := held _ belongs
    rw [← show marks (ds.map t.f) ∘ t.f = marks [u,r,y,x] from t.map ds]
    apply t.answer
    rw [show full = On [31,124,0,62] from put_on [124,0,62] 31]
    refine .inr ⟨z,⟨fresh,away⟩,?_⟩
    rw [put_on]
    exact safe

private theorem fits {a b c m : Nat} {bs : List Bag} {u : Cell}
    (hit : (allowed a b c m bs).testBit u.val = true) :
    ∃ t ∈ bs, u ∈ t.2 ∧ split [a,b,c,t.1] m = true := by
  induction bs with
  | nil => simp [allowed] at hit
  | cons t ts ih =>
    rw [allowed,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h|h
    · split at h
      · exact ⟨t,List.mem_cons_self,(lineMask_spec _ _).mp h,by assumption⟩
      simp at h
    obtain ⟨v,mem,good⟩ := ih h
    exact ⟨v,List.mem_cons_of_mem _ mem,good⟩

def matrix (a b m : Nat) (bs : List Bag) : List Bag → Nat
  | [] => 0
  | t :: ts => raster (allowed a b t.1 m bs) t.2 ||| matrix a b m bs ts

private theorem raster_sub {a b c m : Nat} {bs : List Bag} {xs : List Cell} {r u : Cell}
    (hit : (raster (allowed a b c m bs) xs).testBit (atPair r u) = true) :
    r ∈ xs ∧ ∃ t ∈ bs, u ∈ t.2 ∧ split [a,b,c,t.1] m = true := by
  have existsList : ∃ ys, allowed a b c m bs = lineMask ys := by
    clear hit
    induction bs with
    | nil => exact ⟨[],rfl⟩
    | cons t ts ih =>
      obtain ⟨ys,eq⟩ := ih
      rw [allowed,eq]
      split
      · refine ⟨t.2 ++ ys,?_⟩
        have append (us vs : List Cell) : lineMask us ||| lineMask vs = lineMask (us ++ vs) := by
          induction us with
          | nil => simp [lineMask]
          | cons z us rec => simp only [List.cons_append,lineMask,← rec,Nat.or_assoc]
        apply append
      exact ⟨ys,by simp⟩
  obtain ⟨ys,eq⟩ := existsList
  rw [eq,raster_spec] at hit
  exact ⟨hit.1,fits (by rw [eq,lineMask_spec]; exact hit.2)⟩

private theorem matrix_sound {a b m : Nat} {bs vs : List Bag} {r u : Cell}
    (hit : (matrix a b m bs vs).testBit (atPair r u) = true) :
    ∃ t ∈ vs, r ∈ t.2 ∧ ∃ v ∈ bs, u ∈ v.2 ∧ split [a,b,t.1,v.1] m = true := by
  induction vs with
  | nil => simp [matrix] at hit
  | cons t ts ih =>
    rw [matrix,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h|h
    · exact ⟨t,List.mem_cons_self,raster_sub h⟩
    obtain ⟨v,mem,good⟩ := ih h
    exact ⟨v,List.mem_cons_of_mem _ mem,good⟩



def legal (t : Move) (p : Plan) (bs : List Bag) (x y : Cell) : Bool :=
    let used := lineMask (space p)
    used.testBit (t.f x).val && used.testBit (t.f y).val &&
        bs.all fun b => b.2.all fun z => used.testBit (t.f z).val && (p.g.bits (t.f z) == b.1)

def network (t : Move) (p : Plan) (bs : List Bag) (x y : Cell) (m : Nat) : Nat :=
    matrix (p.g.bits (t.f x)) (p.g.bits (t.f y)) m bs bs

theorem fromNet {p : Plan} (held : SPushNet.Ready p) (t : Move) (x y : Cell) (bs : List Bag) (m : Nat)
    (ok : legal t p bs x y = true) : OpenPair x y (network t p bs x y m) := by
    intro r u hit _
    obtain ⟨s,hs,rs,v,hv,uv,check⟩ := matrix_sound hit
    simp only [legal,Bool.and_eq_true,List.all_eq_true,lineMask_spec,beq_iff_eq] at ok
    obtain ⟨hr,er⟩ := ok.2 s hs r rs
    obtain ⟨hu,eu⟩ := ok.2 v hv u uv
    have yes : split ([t.f x,t.f y,t.f r,t.f u].map p.g.bits) m = true := by
        simp only [List.map_cons,List.map_nil,er,eu]
        exact check
    have independent : Independent p.g [t.f u,t.f r,t.f y,t.f x] := by
        intro w
        obtain ⟨i,_,h⟩ := split_ok yes w
        refine ⟨i,fun j hj => h _ ?_⟩
        simpa [or_comm,or_left_comm,or_assoc] using hj
    rw [← t.map [u,r,y,x]]
    apply t.answer
    rw [show full = On [31,124,0,62] from put_on [124,0,62] 31]
    refine held [t.f u,t.f r,t.f y,t.f x] ?_ independent
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact hu
    · exact hr
    · exact ok.1.2
    exact ok.1.1

end Cube5.SPushCut


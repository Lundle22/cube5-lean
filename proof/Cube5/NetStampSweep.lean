import Cube5.NetStampRank
namespace Cube5.NetStamp.Sweep
open Network Packed QuadMask Delay Rows Project

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

def rd (n : Nat) (x : Cell) := bit n (Nat.shiftLeft x.val 7)
def adjust (i : Cell) (p v : Nat) := bif rd v i then Nat.xor v p else v

def scan (a b c : Cell) : Board → Nat → Nat → Nat → Nat → Nat
  | [], x, y, z, acc =>
    bif Nat.beq x 0 || Nat.beq y 0 || Nat.beq z 0 then 0 else trim 16384 (collapse acc)
  | m :: ms, x, y, z, acc =>
    let p := adjust a x (triple m)
    let q := adjust b y p
    let r := adjust c z q
    bif rd p a then scan a b c ms p y z acc else
    bif rd q b then scan a b c ms x q z acc else
    bif rd r c then scan a b c ms x y r acc else
    scan a b c ms x y z (Nat.lor acc r)

private theorem trim_ok {i k : Nat} (n : Nat) (lt : i < k) :
    (trim k n).testBit i = n.testBit i := by
  change (n &&& ((1 <<< k) - 1)).testBit i = _
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    decide_eq_true lt,Bool.and_true]

private theorem pickLo {i k : Nat} (x y : Nat) (lt : i < k) :
    (fuse k x y).testBit i = x.testBit i := by
  change (trim k x ||| (y <<< k)).testBit i = _
  rw [Nat.testBit_or,trim_ok _ lt,Nat.testBit_shiftLeft]
  simp [Nat.not_le.mpr lt]

private theorem pickHi (x y i k : Nat) :
    (fuse k x y).testBit (k+i) = y.testBit i := by
  change ((x &&& ((1 <<< k)-1)) ||| (y <<< k)).testBit (k+i) = _
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.shiftLeft_eq,
    Nat.one_mul,Nat.testBit_two_pow_sub_one]
  simp [Nat.add_sub_cancel_left]; omega

private theorem row_ok {dom : Nat} {m : Plane} {c d : Bool} (ok : checked dom m = true)
    (r u : Cell) (nz : (c || d) = true) :
    (triple m).testBit (rowIndex c d (atPair r u)) =
      ((c && bitRow m r) ^^ (d && bitRow m u)) := by
  have lo : atPair r u < 16384 := by unfold atPair; omega
  obtain ⟨_,a,b⟩ := valid ok r u
  cases d <;> cases c <;> simp only [triple,rowIndex,cond_true,cond_false] at *
  · contradiction
  · rw [pickLo _ _ lo,a]; simp
  · rw [pickHi,pickLo _ _ lo,b]; simp
  rw [pickHi,pickHi]
  change (m.across ^^^ m.down).testBit _ = _
  rw [Nat.testBit_xor,a,b]
  simp

private theorem collapsed {n j : Nat} {c d : Bool} (nz : (c || d) = true)
    (h : (collapse n).testBit j = true) :
    n.testBit (rowIndex c d j) = true := by
  change (n &&& ((n >>> 16384) &&& (n >>> 32768))).testBit j = true at h
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at h
  cases d <;> cases c <;> simp only [rowIndex,cond_true,cond_false]
  · contradiction
  · exact h.1
  · exact h.2.1
  rw [← Nat.add_assoc]
  exact h.2.2


def Good (ms : Board) (n : Nat) : Prop := Span ms (rd n) ∧
  ∀ i j c d, (c || d) = true → n.testBit (rowIndex c d (atPair i j)) =
    ((c && rd n i) ^^ (d && rd n j))

variable {ms ls : Board} {i j a b c r u : Cell} {p q x y z acc : Nat} {m : Plane}

private theorem rowRd (n : Nat) (i : Cell) :
    rd n i = n.testBit (atPair i 0) := by
  rw [rd,bitEq]
  congr 1
  change i.val <<< 7 = 128*i.val + 0
  rw [Nat.shiftLeft_eq]
  omega

theorem good {dom : Nat} (h : checked dom m = true) (mem : m ∈ ms) : Good ms (triple m) := by
  have eq : rd (triple m) = bitRow m := by
    funext i
    rw [rowRd]
    simpa [rowIndex] using row_ok (c:=true) (d:=false) h i 0 rfl
  unfold Good
  rw [eq]
  exact ⟨includeRow mem,fun i j _ _ nz => row_ok h i j nz⟩

theorem zeroGood (ms : Board) : Good ms 0 := by
  have eq : rd 0 = fun _ => false := by funext i; simp [rowRd]
  unfold Good
  rw [eq]
  exact ⟨zero _,by simp⟩

theorem rdAdjust (i : Cell) (p q : Nat) :
    rd (adjust i p q) = addIf (rd q) (rd p) (rd q i) := by
  funext j
  unfold adjust
  cases rd q i <;> simp [addIf,rowRd]
  exact Nat.testBit_xor _ _ _

theorem preserve (hq : Good ms q) (hp : Good ms p) (i : Cell) :
    Good ms (adjust i p q) := by
  refine ⟨by rw [rdAdjust]; exact add_ok hq.1 hp.1 _,?_⟩
  intro j k s t nz
  rw [rdAdjust]
  unfold adjust
  cases rd q i
  · simpa only [cond_false,addIf,Bool.false_and,Bool.xor_false] using hq.2 j k s t nz
  rw [cond_true]
  change (q ^^^ p).testBit _ = _
  rw [Nat.testBit_xor,hq.2 _ _ _ _ nz,hp.2 _ _ _ _ nz]
  exact (show ∀ s t a b c d : Bool, (((s && a) ^^ (t && b)) ^^ ((s && c) ^^ (t && d))) =
    ((s && (a ^^ (true && c))) ^^ (t && (b ^^ (true && d)))) by decide) _ _ _ _ _ _

theorem keeps (a : Cell) (h : rd q i = false) (v : rd p i = false) :
    rd (adjust a p q) i = false := by simp [rdAdjust,addIf,h,v]

def Carry (ms : Board) (a b c : Cell) (acc : Nat) : Prop :=
  ∀ j, acc.testBit j = true →
    ∃ v, Good ms v ∧ rd v a = false ∧ rd v b = false ∧ rd v c = false ∧ v.testBit j = true

def Pivot (ms : Board) (i : Cell) (n : Nat) : Prop :=
  Good ms n ∧ (n ≠ 0 → rd n i = true)
theorem solve {dom : Nat}
    (ok : ∀ m ∈ ms, checked dom m = true)
    (sub : ls ⊆ ms)
    (px : Pivot ms a x) (py : Pivot ms b y) (pz : Pivot ms c z)
    (ya : rd y a = false) (za : rd z a = false) (zb : rd z b = false)
    (carry : Carry ms a b c acc)
    (hit : (scan a b c ls x y z acc).testBit (atPair r u) = true) :
    Rank r u (Span ms) [a,b,c] := by
  induction ls generalizing x y z acc with
  | nil =>
    rw [scan] at hit
    cases e : (Nat.beq x 0 || Nat.beq y 0 || Nat.beq z 0) with
    | true => simp [e] at hit
    | false =>
      rw [e,cond_false,trim_ok _ (by unfold atPair; omega)] at hit
      have notZero (j : Nat) (e : Nat.beq j 0 = false) : j ≠ 0 := by intro h; subst j; contradiction
      simp only [Bool.or_eq_false_iff] at e
      refine ⟨⟨_,px.1.1,px.2 (notZero _ e.1.1)⟩,⟨_,⟨py.1.1,ya⟩,py.2 (notZero _ e.1.2)⟩,⟨_,⟨⟨pz.1.1,za⟩,zb⟩,pz.2 (notZero _ e.2)⟩,?_⟩
      intro d f nz
      obtain ⟨v,gv,va,vb,vc,goodBit⟩ := carry _ (collapsed nz hit)
      rw [gv.2 r u _ _ nz] at goodBit
      exact ⟨_,⟨⟨⟨gv.1,va⟩,vb⟩,vc⟩,goodBit⟩
  | cons m ls ih =>
    obtain ⟨mem,rest⟩ := List.cons_subset.mp sub
    let p := adjust a x (triple m)
    let q := adjust b y p
    let t := adjust c z q
    have gp : Good ms p := preserve (good (ok m mem) mem) px.1 a
    have gq : Good ms q := preserve gp py.1 b
    have gt : Good ms t := preserve gq pz.1 c
    change (bif rd p a then scan a b c ls p y z acc else
        bif rd q b then scan a b c ls x q z acc else
        bif rd t c then scan a b c ls x y t acc else
        scan a b c ls x y z (Nat.lor acc t)).testBit _ = true at hit
    cases e : rd p a with
    | true =>
      rw [e,cond_true] at hit
      exact ih rest ⟨gp,fun _ => e⟩ py pz ya za zb carry hit
    | false =>
      rw [e,cond_false] at hit
      have qa : rd q a = false := keeps b e ya
      cases f : rd q b with
      | true =>
        rw [f,cond_true] at hit
        exact ih rest px ⟨gq,fun _ => f⟩ pz qa za zb carry hit
      | false =>
        rw [f,cond_false] at hit
        have ta : rd t a = false := keeps c qa za
        have tb : rd t b = false := keeps c f zb
        cases g : rd t c with
        | true =>
          rw [g,cond_true] at hit
          exact ih rest px py ⟨gt,fun _ => g⟩ ya ta tb carry hit
        | false =>
          rw [g,cond_false] at hit
          refine ih rest px py pz ya za zb ?_ hit
          intro j hj
          change (acc ||| t).testBit j = true at hj
          rw [Nat.testBit_or,Bool.or_eq_true] at hj
          exact hj.elim (carry j) fun e => ⟨t,gt,ta,tb,g,e⟩

def matrix (a b c : Cell) (ms : Board) : Nat := scan a b c ms 0 0 0 0

theorem verified {xs ys : List Cell} {dom : Nat}
    (report : Project.Report xs ys ms) (check : ms.all (fastChecked dom) = true)
    (a b c : Cell) : Double.Report ([a,b,c] ++ xs) ys (matrix a b c ms) := by
  intro r u bit
  rw [fastChecked_eq,List.all_eq_true] at check
  have rep : Represents ms := fun m h i j => (valid (check m h) i j).2
  have empty (i : Cell) : rd 0 i = false := by simp [rowRd]
  have pv (i : Cell) : Pivot ms i 0 := ⟨zeroGood ms,by simp⟩
  apply report
  exact ranked rep (solve check (by exact List.Subset.refl ms) (pv a) (pv b) (pv c)
    (empty a) (empty a) (empty b) (by intro i h; simp at h) bit)

end Cube5.NetStamp.Sweep

#print axioms Cube5.NetStamp.Sweep.verified

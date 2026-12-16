import Cube5.NetStampRowsCheck

namespace Cube5.NetStamp.Rows
set_option exponentiation.threshold 50000
open Network Pairs Packed QuadMask TriGrid

abbrev Board := List Plane

def encodeN : Board → Nat → Nat → Nat
  | [], _, _ => 0
  | m :: ms, p, w =>
    let n := Nat.shiftRight w 1
    let lo := encodeN ms p n
    let hi := bif bit m.single p then Nat.xor lo (Nat.sub (Nat.shiftLeft 1 n) 1) else lo
    Nat.lor (Nat.land lo (Nat.sub (Nat.shiftLeft 1 n) 1)) (Nat.shiftLeft hi n)
def active : Board → Nat
  | [] => 0
  | m::ms => Nat.lor m.single (active ms)
def verifyN (g : Wiring) (b : Board) (w s : Nat) : Nat → Bool
  | 0 => true
  | i+1 =>
    (!bit s i || Nat.beq (encodeN b i w) (g.bits ⟨i%125,Nat.mod_lt _ (by decide)⟩)) && verifyN g b w s i

private theorem to_encode (p : Cell) (b : Board) :
    encodeN b p.val (2^b.length) = encode b p := by
  induction b with
  | nil => rfl
  | cons m ms ih =>
    have half : Nat.shiftRight (2^ms.length.succ) 1 = 2^ms.length := by
      change 2^ms.length.succ >>> 1 = _
      rw [Nat.shiftRight_eq_div_pow,Nat.pow_succ,Nat.pow_one,Nat.mul_div_cancel _ (by decide)]
    rw [encodeN,encode,List.length_cons,half,ih,bitEq]
    have sh : Nat.shiftLeft 1 (2^ms.length) = 2^2^ms.length := by
      change (1 <<< 2^ms.length) = _
      rw [Nat.shiftLeft_eq,Nat.one_mul]
    rw [sh]
    unfold bitRow
    cases m.single.testBit p.val <;> rfl

theorem active_ok {m : Plane} {b : Board} (mem : m ∈ b) (v : Cell)
    (h : bitRow m v = true) : (active b).testBit v.val = true := by
  induction b with
  | nil => cases mem
  | cons c cs ih =>
    change (c.single ||| active cs).testBit _ = _
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp mem with rfl|e
    · exact .inl h
    exact .inr (ih e)

def diag125 : Nat := hexValue% "1000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000001"
def stripes128 : Nat := hexValue% "fffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffe"
def fastChecked (domain : Nat) (m : Plane) : Bool :=
  Nat.beq (Nat.land m.single domain) m.single && Nat.beq m.down (TriGrid.tile m.single 128 7) &&
    Nat.beq (Nat.land (Nat.xor m.across m.down) diag125) 0 &&
    Nat.beq (Nat.land (Nat.xor m.across (Nat.shiftLeft m.across 1)) stripes128) 0

private theorem diag125_ok : diag125 = diagonal 125 := by decide +kernel
private theorem stripes128_ok : stripes128 = TriGrid.tile (2^128-2) 128 7 := by decide +kernel

theorem fastChecked_eq (n : Nat) : fastChecked n = checked n := by
  funext m
  unfold fastChecked checked
  rw [diag125_ok,stripes128_ok,eqNat,eqNat,eqNat,eqNat]
  rfl

def fitsIn (domain : Nat) (p : Plan) (b : Board) : Bool :=
  b.all (fastChecked domain) && verifyN p.g b (2^b.length) (active b) 125

def fits (p : Plan) (b : Board) : Bool := fitsIn (lineMask (space p)) p b

def stampMask : List Stamp → Nat
  | [] => 0
  | c :: cs => Nat.lor c.cells (stampMask cs)

theorem stampMask_eq (cs : List Stamp) :
    stampMask cs = lineMask ((payload cs).flatMap (Packed.slots catalog)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change c.cells ||| stampMask cs =
      lineMask (Packed.slots catalog c.word ++ (payload cs).flatMap (Packed.slots catalog))
    rw [or_mask,c.valid.2.1,ih]

def Ready (b : Board) : Prop := ∃ p, Sound p ∧ fits p b = true

theorem certify {p : Plan} (h : Sound p) (b : Board) (ok : fits p b = true) : Ready b :=
  ⟨p,h,ok⟩

theorem certifyStamped {p : Plan} (h : Sound p) (b : Board) (cs : List Stamp)
    (eq : p.ws = payload cs)
    (ok : fitsIn (stampMask cs ||| lineMask p.roots) p b = true) : Ready b := by
  apply certify h
  rw [fits,space,or_mask,eq,← stampMask_eq]
  exact ok

theorem decode {b : Board} {g : Wiring} {n : Nat} {p : Cell}
    (ok : verifyN g b (2^b.length) (active b) n = true) (hi : p.val < n)
    (inside : (active b).testBit p.val = true) : encode b p = g.bits p := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [verifyN,Bool.and_eq_true,Bool.or_eq_true,bitEq,Nat.beq_eq] at ok
    by_cases eq : n = p.val
    · subst n
      have same : (⟨p.val%125,Nat.mod_lt _ (by decide)⟩ : Cell) = p :=
        Fin.ext (Nat.mod_eq_of_lt p.isLt)
      rw [same,to_encode] at ok
      exact ok.1.resolve_left (by simp [inside])
    exact ih ok.2 (by omega)

def trim (k n : Nat) := Nat.land n (Nat.sub (Nat.shiftLeft 1 k) 1)
def fuse (k x y : Nat) := Nat.lor (trim k x) (Nat.shiftLeft y k)
def triple (m : Plane) := fuse 16384 m.across (fuse 16384 m.down (Nat.xor m.across m.down))
def flipAll (b : Bool) (t : Nat) := bif b then Nat.xor t (Nat.sub (Nat.shiftLeft 1 49152) 1) else t
def sample (m : Plane) (x y : Cell) :=
  let t := triple m
  let f := bit m.single x.val
  let g := bit m.single y.val
  fuse 49152 t (fuse 49152 (flipAll f t) (fuse 49152 (flipAll g t) (flipAll (f ^^ g) t)))
def batch (x y : Cell) : Board → Nat
  | [] => 0
  | m :: ms => Nat.lor (sample m x y) (batch x y ms)
def collapse (n : Nat) := Nat.land n (Nat.land (Nat.shiftRight n 16384) (Nat.shiftRight n 32768))
def project (ms : Board) (x y : Cell) : Nat :=
  let big := batch x y ms
  let both := Nat.land big (Nat.shiftRight big 98304)
  let result := Nat.land both (Nat.shiftRight both 49152)
  bif bit (collapse big) (atPair x y) then trim 16384 (collapse result) else 0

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

def rowIndex (c d : Bool) (j : Nat) :=
  bif d then (bif c then 16384+(16384+j) else 16384+j) else j
def index4 (a b : Bool) (j : Nat) :=
  bif b then (bif a then 49152+(49152+(49152+j)) else 49152+(49152+j))
  else (bif a then 49152+j else j)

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

private theorem sample_ok {dom : Nat} {m : Plane} {c d : Bool} (ok : checked dom m = true)
    (x y r u : Cell) (a b : Bool) (nz : (c || d) = true) :
    (sample m x y).testBit (index4 a b (rowIndex c d (atPair r u))) =
      dot x y r u a b c d (bitRow m) := by
  let j := rowIndex c d (atPair r u)
  have low : j < 49152 := by
    cases d <;> cases c <;> simp [j,rowIndex,atPair] <;> omega
  have flip (q : Bool) :
      (flipAll q (triple m)).testBit j = (q ^^ (triple m).testBit j) := by
    cases q
    · simp [flipAll]
    change (triple m ^^^ ((1 <<< 49152) - 1)).testBit _ = _
    rw [Nat.testBit_xor,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,
      decide_eq_true low,Bool.xor_comm]
  have row := row_ok ok r u nz
  unfold sample
  dsimp only
  change (_ : Nat).testBit (index4 a b j) = _
  change (triple m).testBit j = _ at row
  cases b <;> cases a <;> simp only [index4,cond_true,cond_false,pickHi,pickLo _ _ low,flip,
    row,dot,Bool.true_and,Bool.false_and,Bool.false_xor,Bool.xor_false,Bool.xor_assoc,bitEq] <;> rfl

private theorem witness {dom : Nat} {ms : Board} {c d : Bool}
    (ok : ms.all (checked dom) = true)
    (x y r u : Cell) (a b : Bool) (nz : (c || d) = true)
    (hit : (batch x y ms).testBit (index4 a b (rowIndex c d (atPair r u))) = true) :
    ∃ m ∈ ms, dot x y r u a b c d (bitRow m) = true := by
  induction ms with
  | nil => simp [batch] at hit
  | cons m ms ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    change (sample m x y ||| batch x y ms).testBit _ = true at hit
    rw [Nat.testBit_or,Bool.or_eq_true,sample_ok ok.1 x y r u a b nz] at hit
    rcases hit with v|v
    · exact ⟨m,List.mem_cons_self,v⟩
    obtain ⟨n,mem,e⟩ := ih ok.2 v
    exact ⟨n,List.mem_cons_of_mem _ mem,e⟩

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

private theorem corners {n j : Nat}
    (h : ((n &&& (n >>> 98304)) &&& ((n &&& (n >>> 98304)) >>> 49152)).testBit j = true)
    (a b : Bool) : n.testBit (index4 a b j) = true := by
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at h
  cases b <;> cases a <;> simp only [index4,cond_true,cond_false]
  · exact h.1.1
  · exact h.2.1
  · rw [← Nat.add_assoc]; exact h.1.2
  rw [show 49152 + (49152 + (49152 + j)) = 98304 + (49152 + j) by omega]
  exact h.2.2

private theorem extract {x y r u : Cell} {ms : Board} {dom : Nat}
    (ok : ms.all (checked dom) = true)
    (hit : (project ms x y).testBit (atPair r u) = true)
    (a b c d : Bool) (nz : (a || b || c || d) = true) :
    ∃ m ∈ ms, dot x y r u a b c d (bitRow m) = true := by
  unfold project at hit
  dsimp only at hit
  rw [bitEq] at hit
  cases pair : (collapse (batch x y ms)).testBit (atPair x y) with
  | false => simp [pair] at hit
  | true =>
    rw [pair,cond_true,trim_ok _ (by unfold atPair; omega)] at hit
    by_cases cd : (c || d) = true
    · exact witness ok x y r u a b cd (corners (collapsed cd hit) a b)
    have ab : (a || b) = true := by
      cases c <;> cases d <;> simp_all
    obtain ⟨m,hm,e⟩ := witness ok x y x y false false ab (collapsed ab pair)
    refine ⟨m,hm,?_⟩
    cases c <;> cases d <;> first | contradiction | simpa [dot] using e

theorem give {b : Board} (h : Ready b) (x y : Cell) :
    Answered x y (project b x y) := by
  intro r u hit
  obtain ⟨p,validPlan,ok⟩ := h
  rw [fits,fitsIn,fastChecked_eq,Bool.and_eq_true] at ok
  have take := extract ok.1 hit
  have basis : Detects b x y r u := by
    intro i j k l nz
    obtain ⟨m,hm,dot⟩ := take i j k l nz
    exact ⟨_,includeRow hm,dot⟩
  have inc (m : Plane) (mem : m ∈ b) (v : Cell) (inside : bitRow m v = true) :
      v ∈ space p ∧ (active b).testBit v.val = true :=
    ⟨(lineMask_spec _ _).mp ((valid (List.all_eq_true.mp ok.1 _ mem) v v).1 inside), active_ok mem v inside⟩
  have support (v : Cell) (hv : v ∈ [u,r,y,x]) : v ∈ space p ∧ (active b).testBit v.val = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · obtain ⟨m,hm,e⟩ := take false false false true rfl
      exact inc m hm _ (by simpa [dot] using e)
    · obtain ⟨m,hm,e⟩ := take false false true false rfl
      exact inc m hm _ (by simpa [dot] using e)
    · obtain ⟨m,hm,e⟩ := take false true false false rfl
      exact inc m hm _ (by simpa [dot] using e)
    · obtain ⟨m,hm,e⟩ := take true false false false rfl
      exact inc m hm _ (by simpa [dot] using e)
  apply validPlan [u,r,y,x] (fun {_} hv => (support _ hv).1)
  · intro w
    obtain ⟨f,hf,fx,fy,fr,fu⟩ := full basis w
    obtain ⟨i,_,ei⟩ := realize hf
    refine ⟨i,fun v hv => ?_⟩
    rw [← decode ok.2 v.isLt (support v hv).2,ei]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> assumption

end Cube5.NetStamp.Rows
#print axioms Cube5.NetStamp.Rows.give

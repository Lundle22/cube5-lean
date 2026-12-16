import Cube5.Geometry

namespace Cube5.Lattice
abbrev Digit := Fin 5
def cell (x y z : Digit) : Cell := ⟨x.val + 5*y.val + 25*z.val,by omega⟩

theorem coordinates : (∀ p : Cell, ∃ x y z, cell x y z = p) ∧
    (∀ x y z i j k, cell x y z = cell i j k → x = i ∧ y = j ∧ z = k) := by
  constructor
  · intro p
    exact ⟨⟨p.val % 5, by omega⟩,⟨p.val / 5 % 5,by omega⟩,⟨p.val / 25,by omega⟩,by
      apply Fin.ext; simp [cell]; omega⟩
  intro x y z i j k eq
  have h := congrArg Fin.val eq
  simp only [cell] at h
  exact ⟨Fin.ext (by omega),Fin.ext (by omega),Fin.ext (by omega)⟩

def Linear (x : Digit → Digit) (d : Int) :=
  ∀ t : Digit, (x t).val = ((x 0).val : Int) + d * (t.val : Int)

/-- Five successive lattice points with any fixed nonzero integer displacement. -/
def Straight (a : Marks) : Prop :=
  ∃ (x y z : Digit → Digit) (dx dy dz : Int), (dx ≠ 0 ∨ dy ≠ 0 ∨ dz ≠ 0) ∧
    Linear x dx ∧ Linear y dy ∧ Linear z dz ∧
    ∀ t, a (cell (x t) (y t) (z t))

private abbrev Mode := Fin 7
private def loc (k : Mode) (t : Digit) : Digit :=
  if h : k.val < 5 then ⟨k.val,h⟩ else if k.val = 5 then t else ⟨4-t.val,by omega⟩
private def delta (k : Mode) : Int := if k.val < 5 then 0 else if k.val = 5 then 1 else -1
private def row (x y z : Mode) : List Cell :=
  (List.finRange 5).map fun t => cell (loc x t) (loc y t) (loc z t)

private theorem classify (f : Digit → Digit) (d : Int) (h : Linear f d) :
    ∃ k, f = loc k ∧ d = delta k := by
  have last := h 4
  change ((f 4).val : Int) = ((f 0).val : Int) + d * 4 at last
  have cases : d = 0 ∨ d = 1 ∨ d = -1 := by omega
  rcases cases with rfl|rfl|rfl
  · let k : Mode := ⟨(f 0).val,by omega⟩
    have low : k.val < 5 := (f 0).isLt
    refine ⟨k,?_,by simp [delta,low]⟩
    funext i; apply Fin.ext
    have eq := h i
    simp only [Int.zero_mul,Int.add_zero] at eq
    rw [loc,dif_pos low]
    exact Int.ofNat_inj.mp eq
  · refine ⟨5,?_,by decide⟩
    funext i; apply Fin.ext
    have e := h i
    change (f i).val = i.val
    omega
  refine ⟨6,?_,by decide⟩
  funext i; apply Fin.ext
  have e := h i
  change (f i).val = 4 - i.val
  omega

set_option maxHeartbeats 90000000
set_option maxRecDepth 30000

private theorem straightMode : ∀ k, Linear (loc k) (delta k) := by
  unfold Linear; decide +kernel

private theorem found : ∀ x y z : Mode,
    delta x ≠ 0 ∨ delta y ≠ 0 ∨ delta z ≠ 0 →
    row x y z ∈ lines ∨ (row x y z).reverse ∈ lines := by decide +kernel

private theorem generated : ∀ l ∈ lines, ∃ x ∈ List.finRange 7, ∃ y ∈ List.finRange 7, ∃ z ∈ List.finRange 7,
    (delta x ≠ 0 ∨ delta y ≠ 0 ∨ delta z ≠ 0) ∧ row x y z = l := by decide +kernel

theorem exact_lines (a : Marks) : Win a ↔ Straight a := by
  constructor
  · rintro ⟨l,hl,own⟩
    obtain ⟨x,_,y,_,z,_,n,rfl⟩ := generated _ hl
    exact ⟨loc x,loc y,loc z,delta x,delta y,delta z,n,straightMode _,straightMode _,
      straightMode _,fun t => own _ (List.mem_map.mpr ⟨t,(show ∀ w : Digit, w ∈ List.finRange 5 by decide) t,rfl⟩)⟩
  rintro ⟨x,y,z,dx,dy,dz,n,hx,hy,hz,own⟩
  obtain ⟨i,rfl,rfl⟩ := classify x dx hx
  obtain ⟨j,rfl,rfl⟩ := classify y dy hy
  obtain ⟨k,rfl,rfl⟩ := classify z dz hz
  have ok (p : Cell) (h : p ∈ row i j k) : a p := by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    exact own t
  exact (found i j k n).elim (fun h => ⟨_,h,ok⟩)
    (fun h => ⟨_,h,fun p m => ok p (List.mem_reverse.mp m)⟩)

end Cube5.Lattice
#print axioms Cube5.Lattice.exact_lines

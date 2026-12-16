import Cube5.FamilySideForest

namespace Cube5.FamilySide.Forest
open Packed
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000



private def unit0 := stamp 150518027376880066956381 1038459371706966300469359157739028480 162417887896746802774760874835976 (by decide +kernel)
private def unit1 := stamp 9029207970675037314160 5483227741889607189091740841500868736 604463200289490553176064 (by decide +kernel)
private def unit2 := stamp 809862656574707220445295 858705449838459368625082990592 17747108503545499381933805666304 (by decide +kernel)
private def unit3 := stamp 8331492108415109667898 103004217172145008248016115656032256 121694468955589581430832020586496 (by decide +kernel)
private def unit4 := stamp 1192215558716167824732 19995216 425541888550511365677121536 (by decide +kernel)
private def unit5 := stamp 238281963049229471627608 690081555808256 17950130575474679103109464064 (by decide +kernel)
private def unit6 := stamp 999843935366227 415568264003327929352192 653632340742680789544786198528 (by decide +kernel)
private def unit7 := stamp 2566412083127379 3987684066582918397117103796264108032 316912650057057420742919981072 (by decide +kernel)
private def unit8 := stamp 81695883190121035665758 317231816213604714045979500800 9518524445633936359424 (by decide +kernel)
private def unit9 := stamp 28768605382678 20282428965372714947964846473216 147573952607124717568 (by decide +kernel)
private def unit10 := stamp 11995137 2475880152357736844636454912 1024 (by decide +kernel)
private def unit11 := stamp 6325249 281483566645248 576460752303423488 (by decide +kernel)
private def unit12 := stamp 14956545 20769187434139310514121985316896768 1073741824 (by decide +kernel)
private def unit13 := stamp 3540993 134217732 16384 (by decide +kernel)
private def unit14 := stamp 10120193 151115727451828781056000 16384 (by decide +kernel)
private def unit15 := stamp 10094593 151115727451828646838276 16384 (by decide +kernel)
private def unit16 := stamp 8032257 2305843077933170688 512 (by decide +kernel)
private def unit17 := stamp 7392257 74309393851613184 18446744073709551616 (by decide +kernel)
private def unit18 := stamp 3408897 67108866 128 (by decide +kernel)
private def unit19 := stamp 7791617 720575940379279360 39614081257132168796771975168 (by decide +kernel)
private def unit20 := stamp 14321665 649037107316853453566329221021696 536870912 (by decide +kernel)
private def unit21 := stamp 11334657 77371254761179276394889216 512 (by decide +kernel)
private def unit22 := stamp 11309057 77371252455336335900672000 512 (by decide +kernel)
private def unit23 := stamp 8052737 2377900603251621888 18446744073709551616 (by decide +kernel)
private def unit24 := stamp 8047617 2308094809027379200 18446744073709551616 (by decide +kernel)
private def unit25 := stamp 6711297 2251799880794112 128 (by decide +kernel)
private def unit26 := stamp 6685697 2251799813685250 128 (by decide +kernel)
private def unit27 := stamp 7790593 648518346341351424 39614081257132168796771975168 (by decide +kernel)
private def unit28 := stamp 7528449 216172782113783808 39614081257132168796771975168 (by decide +kernel)
private def unit29 := stamp 14347265 649037107316854030027064344576000 536870912 (by decide +kernel)
private def unit30 := stamp 7768065 576460769483292672 536870912 (by decide +kernel)
private def unit31 := stamp 10547201 1208926972536133781553152 64 (by decide +kernel)
private def unit32 := stamp 7260161 37154696925806592 9223372036854775808 (by decide +kernel)
private def unit33 := stamp 13472769 7605903601369376408980219232256 20282409603651670423947251286016 (by decide +kernel)
private def unit34 := stamp 4597761 34359739392 4 (by decide +kernel)
private def unit35 := stamp 3937281 1073741856 2 (by decide +kernel)
private def unit36 := stamp 13189121 1267651809154049016125877911552 64 (by decide +kernel)
private def unit37 := stamp 13168641 1267650600229382323001310052352 64 (by decide +kernel)
private def unit38 := stamp 7920641 1188950301625810944 9223372036854775808 (by decide +kernel)
private def unit39 := stamp 7915521 1154047404513689600 9223372036854775808 (by decide +kernel)
private def unit40 := stamp 13471745 6338253001141147007483516026880 20282409603651670423947251286016 (by decide +kernel)
private def unit41 := stamp 13340673 3802951800684688204490109616128 20282409603651670423947251286016 (by decide +kernel)
private def unit42 := stamp 7900161 1152921538966585344 4 (by decide +kernel)
private def unit43 := stamp 7874561 1152921504606848000 4 (by decide +kernel)
private def unit44 := stamp 10516481 1208925819614630248448000 2 (by decide +kernel)
private def unit45 := stamp 10490881 1208925819614629174706208 2 (by decide +kernel)
private def unit46 := stamp 8260609 9223372036854775816 67108864 (by decide +kernel)
private def unit47 := stamp 16186369 10633823966279326992453828519097532416 67108864 (by decide +kernel)
private def unit48 := stamp 16124929 10633823966279326983230456482242756616 67108864 (by decide +kernel)

private theorem tree0 {a : Marks} (h : Sparse a [77,2,27]) :
    Adapt a (lineMask [77,2,27]) 16384 := by
  apply Adapt.pool h (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨tileList [unit13] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit14] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit15] (by decide +kernel), by decide +kernel⟩


private theorem tree1 {a : Marks} (h : Sparse a [82]) :
    Adapt a (lineMask [82]) 0 := by
  apply Adapt.pool h (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact ⟨tileList [] (by decide +kernel), by decide +kernel⟩


private theorem tree2 {a : Marks} (h : Sparse a [86,36,61,51,56,1,26,57,59,34,109]) :
    Adapt a (lineMask [86,36,61,51,56,1,26,57,59,34,109]) 39614081275578912871018398336 := by
  apply Adapt.pool h (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨tileList [unit16,unit17,unit18,unit19,unit20] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit21,unit17,unit18,unit19,unit20] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit22,unit17,unit18,unit19,unit20] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit22,unit23,unit18,unit19,unit20] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit22,unit24,unit18,unit19,unit20] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit22,unit23,unit25,unit19,unit20] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit22,unit23,unit26,unit19,unit20] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit22,unit24,unit18,unit27,unit20] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit22,unit24,unit18,unit28,unit20] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit22,unit24,unit18,unit28,unit29] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit22,unit24,unit18,unit28,unit30] (by decide +kernel), by decide +kernel⟩


private theorem tree3 {a : Marks} (h : Sparse a [100,60,80,50,55,101,102,10,35,5,30]) :
    Adapt a (lineMask [100,60,80,50,55,101,102,10,35,5,30]) 20282409603660893795984106061894 := by
  apply Adapt.pool h (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨tileList [unit31,unit32,unit33,unit34,unit35] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit36,unit32,unit33,unit34,unit35] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit37,unit32,unit33,unit34,unit35] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit36,unit38,unit33,unit34,unit35] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit36,unit39,unit33,unit34,unit35] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit31,unit32,unit40,unit34,unit35] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit31,unit32,unit41,unit34,unit35] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit36,unit32,unit33,unit42,unit35] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit36,unit32,unit33,unit43,unit35] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit37,unit32,unit33,unit34,unit44] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit37,unit32,unit33,unit34,unit45] (by decide +kernel), by decide +kernel⟩


private theorem tree4 {a : Marks} (h : Sparse a [123,3,63]) :
    Adapt a (lineMask [123,3,63]) 67108864 := by
  apply Adapt.pool h (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨tileList [unit46] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit47] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit48] (by decide +kernel), by decide +kernel⟩


/-- The five pools have sizes 3, 1, 11, 11, 3. Each may contain one X,
    independently of every other pool. -/
def allowed : List Cell := [93,77,2,27,82,86,36,61,51,56,1,26,57,59,34,109,100,60,80,50,55,101,102,10,35,5,30,123,3,63]

structure Fits (a : Marks) : Prop where
  support : ∀ p, a p → p ∈ allowed
  part0 : Sparse a [77,2,27]
  part1 : Sparse a [82]
  part2 : Sparse a [86,36,61,51,56,1,26,57,59,34,109]
  part3 : Sparse a [100,60,80,50,55,101,102,10,35,5,30]
  part4 : Sparse a [123,3,63]

theorem safe {a : Marks} (ok : Fits a) : Safe a (On [81,31,124,0,62]) := by
  have base : Adapt a 10633166045628303350842084270094154704 302848386633275522136768185273368 := by
    refine Adapt.fixed (tileList [unit0,unit1,unit2,unit3,unit4,unit5,unit6,unit7,unit8,unit9,unit10,unit11,unit12] (by decide +kernel)) ?_
    intro p hit atk
    have away : ∀ z ∈ allowed, (10633166045628303350842084270094154704 : Nat).testBit z.val = false := by decide +kernel
    exact Bool.false_ne_true ((away p (ok.support p atk)).symm.trans hit)
  refine Adapt.safe (Adapt.join (Adapt.join (Adapt.join (Adapt.join (Adapt.join base (tree0 ok.part0) (by decide +kernel)) (tree1 ok.part1) (by decide +kernel)) (tree2 ok.part2) (by decide +kernel)) (tree3 ok.part3) (by decide +kernel)) (tree4 ok.part4) (by decide +kernel)) ?_ (by decide +kernel)
  intro p atk
  have apart : ∀ z ∈ allowed, z ∉ ([81,31,124,0,62] : List Cell) := by decide +kernel
  exact apart p (ok.support p atk)


end Cube5.FamilySide.Forest


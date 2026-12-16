import Cube5.FamilySideForest

namespace Cube5.FamilySide.ForestMore
open Packed
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000



private def unit0 := stamp 188004099127860513514589 872305872233851189167096863707004928 162264383331875415620673366786056 (by decide +kernel)
private def unit1 := stamp 2695737521997907 831136505488657184981012 633825300114114705146666565632 (by decide +kernel)
private def unit2 := stamp 1715338137823315 5316912062367830728246541285519785984 9903520314283112567937435648 (by decide +kernel)
private def unit3 := stamp 923199398578054875664573 858724188188663395377290936320 17747108503545499381933805666304 (by decide +kernel)
private def unit4 := stamp 1065996338856094155514109 1421700571770364751284188565706113024 141976877954778342047464684519424 (by decide +kernel)
private def unit5 := stamp 6617472813078 20769187434139328960866059043226112 9007217508352000 (by decide +kernel)
private def unit6 := stamp 1192220655764328821818 7420096 425541888543755966236065792 (by decide +kernel)
private def unit7 := stamp 5494493209100903566448 30696348160772764860416 376333772182563276527557935104 (by decide +kernel)
private def unit8 := stamp 37469480178559024974941 10966141423352981472360800081907286024 1218370557083968346259456 (by decide +kernel)
private def unit9 := stamp 1312338652873811 563921152901120 2475880084911828825135906816 (by decide +kernel)
private def unit10 := stamp 9221121 1180591655901783392256 16 (by decide +kernel)
private def unit11 := stamp 11995137 2475880152357736844636454912 1024 (by decide +kernel)
private def unit12 := stamp 14163969 324518553658426726783156020576512 4194304 (by decide +kernel)
private def unit13 := stamp 14321665 649037107316853453566329221021696 536870912 (by decide +kernel)
private def unit14 := stamp 13264897 2535301200456458802993473519616 128 (by decide +kernel)
private def unit15 := stamp 3697665 402653184 618970019642690137449562112 (by decide +kernel)
private def unit16 := stamp 5537793 4402341478400 288230376151711744 (by decide +kernel)
private def unit17 := stamp 10806273 4835703422573704774680576 32768 (by decide +kernel)
private def unit18 := stamp 13239297 2535301200456458802993406410754 128 (by decide +kernel)
private def unit19 := stamp 3408897 67108866 128 (by decide +kernel)
private def unit20 := stamp 3696641 335544320 618970019642690137449562112 (by decide +kernel)
private def unit21 := stamp 3565569 201326592 618970019642690137449562112 (by decide +kernel)
private def unit22 := stamp 5532673 4398180728832 288230376151711744 (by decide +kernel)
private def unit23 := stamp 4221953 4429185024 288230376151711744 (by decide +kernel)
private def unit24 := stamp 10780673 4835703278458520993792000 32768 (by decide +kernel)
private def unit25 := stamp 7503873 144115192370823168 32768 (by decide +kernel)
private def unit26 := stamp 9110529 627189298506124754944 158456325028528675187087900672 (by decide +kernel)
private def unit27 := stamp 7260161 37154696925806592 9223372036854775808 (by decide +kernel)
private def unit28 := stamp 3937281 1073741856 2 (by decide +kernel)
private def unit29 := stamp 4613121 34393292800 72057594037927936 (by decide +kernel)
private def unit30 := stamp 7874561 1152921504606848000 4 (by decide +kernel)
private def unit31 := stamp 13189121 1267651809154049016125877911552 64 (by decide +kernel)
private def unit32 := stamp 9113601 885443715538058477568 158456325028528675187087900672 (by decide +kernel)
private def unit33 := stamp 8979457 332041393326771929088 158456325028528675187087900672 (by decide +kernel)
private def unit34 := stamp 8576001 36929516944438067200 9223372036854775808 (by decide +kernel)
private def unit35 := stamp 8570881 36894614047325945856 9223372036854775808 (by decide +kernel)
private def unit36 := stamp 7239681 36028798092705792 2 (by decide +kernel)
private def unit37 := stamp 7214081 36028797018964000 2 (by decide +kernel)
private def unit38 := stamp 4618241 35433480192 72057594037927936 (by decide +kernel)
private def unit39 := stamp 3957761 1107296256 72057594037927936 (by decide +kernel)
private def unit40 := stamp 7900161 1152921538966585344 4 (by decide +kernel)
private def unit41 := stamp 4597761 34359739392 4 (by decide +kernel)
private def unit42 := stamp 13168641 1267650600229382323001310052352 64 (by decide +kernel)
private def unit43 := stamp 10547201 1208926972536133781553152 64 (by decide +kernel)
private def unit44 := stamp 8032257 2305843077933170688 512 (by decide +kernel)
private def unit45 := stamp 11334657 77371254761179276394889216 512 (by decide +kernel)
private def unit46 := stamp 11309057 77371252455336335900672000 512 (by decide +kernel)
private def unit47 := stamp 11598849 309485019044717105579556864 8388608 (by decide +kernel)
private def unit48 := stamp 14901249 10384594026554665078406061383221248 8388608 (by decide +kernel)
private def unit49 := stamp 14875649 10384593717069664480433029513216000 8388608 (by decide +kernel)

private theorem tree0 {a : Marks} (h : Sparse a [1,26,101,27,28,32,42,57,82]) :
    Adapt a (lineMask [1,26,101,27,28,32,42,57,82]) 618970019930920513601306752 := by
  apply Adapt.pool h (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨tileList [unit14,unit15,unit16,unit17] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit18,unit15,unit16,unit17] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit19,unit15,unit16,unit17] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit18,unit20,unit16,unit17] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit18,unit21,unit16,unit17] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit18,unit20,unit22,unit17] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit18,unit20,unit23,unit17] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit18,unit20,unit22,unit24] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit18,unit20,unit22,unit25] (by decide +kernel), by decide +kernel⟩


private theorem tree1 {a : Marks} (h : Sparse a [68,65,69,50,55,5,30,25,35,10,60,80,100]) :
    Adapt a (lineMask [68,65,69,50,55,5,30,25,35,10,60,80,100]) 158456325037824104817980604486 := by
  apply Adapt.pool h (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨tileList [unit26,unit27,unit28,unit29,unit30,unit31] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit32,unit27,unit28,unit29,unit30,unit31] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit33,unit27,unit28,unit29,unit30,unit31] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit32,unit34,unit28,unit29,unit30,unit31] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit32,unit35,unit28,unit29,unit30,unit31] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit32,unit35,unit36,unit29,unit30,unit31] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit32,unit35,unit37,unit29,unit30,unit31] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit32,unit35,unit37,unit38,unit30,unit31] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit32,unit35,unit37,unit39,unit30,unit31] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit32,unit35,unit37,unit39,unit40,unit31] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit32,unit35,unit37,unit39,unit41,unit31] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit32,unit35,unit37,unit39,unit41,unit42] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit32,unit35,unit37,unit39,unit41,unit43] (by decide +kernel), by decide +kernel⟩


private theorem tree2 {a : Marks} (h : Sparse a [75]) :
    Adapt a (lineMask [75]) 0 := by
  apply Adapt.pool h (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact ⟨tileList [] (by decide +kernel), by decide +kernel⟩


private theorem tree3 {a : Marks} (h : Sparse a [86,36,61]) :
    Adapt a (lineMask [86,36,61]) 512 := by
  apply Adapt.pool h (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨tileList [unit44] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit45] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit46] (by decide +kernel), by decide +kernel⟩


private theorem tree4 {a : Marks} (h : Sparse a [113,63,88]) :
    Adapt a (lineMask [113,63,88]) 8388608 := by
  apply Adapt.pool h (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨tileList [unit47] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit48] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit49] (by decide +kernel), by decide +kernel⟩


private theorem tree5 {a : Marks} (h : Sparse a [121]) :
    Adapt a (lineMask [121]) 0 := by
  apply Adapt.pool h (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact ⟨tileList [] (by decide +kernel), by decide +kernel⟩


/-- The pools have sizes 9, 13, 1, 3, 3, 1. Each may contain one X,
    independently of every other pool. -/
def allowed : List Cell := [93,1,26,101,27,28,32,42,57,82,68,65,69,50,55,5,30,25,35,10,60,80,100,75,86,36,61,113,63,88,121]

structure Fits (a : Marks) : Prop where
  support : ∀ p, a p → p ∈ allowed
  part0 : Sparse a [1,26,101,27,28,32,42,57,82]
  part1 : Sparse a [68,65,69,50,55,5,30,25,35,10,60,80,100]
  part2 : Sparse a [75]
  part3 : Sparse a [86,36,61]
  part4 : Sparse a [113,63,88]
  part5 : Sparse a [121]

theorem safe {a : Marks} (ok : Fits a) : Safe a (On [81,31,124,0,62]) := by
  have base : Adapt a 18598803534021074104666843815945960412 323011335023154239820291786558488 := by
    refine Adapt.fixed (tileList [unit0,unit1,unit2,unit3,unit4,unit5,unit6,unit7,unit8,unit9,unit10,unit11,unit12,unit13] (by decide +kernel)) ?_
    intro p hit atk
    have away : ∀ z ∈ allowed, (18598803534021074104666843815945960412 : Nat).testBit z.val = false := by decide +kernel
    exact Bool.false_ne_true ((away p (ok.support p atk)).symm.trans hit)
  refine Adapt.safe (Adapt.join (Adapt.join (Adapt.join (Adapt.join (Adapt.join (Adapt.join base (tree0 ok.part0) (by decide +kernel)) (tree1 ok.part1) (by decide +kernel)) (tree2 ok.part2) (by decide +kernel)) (tree3 ok.part3) (by decide +kernel)) (tree4 ok.part4) (by decide +kernel)) (tree5 ok.part5) (by decide +kernel)) ?_ (by decide +kernel)
  intro p atk
  have apart : ∀ z ∈ allowed, z ∉ ([81,31,124,0,62] : List Cell) := by decide +kernel
  exact apart p (ok.support p atk)


end Cube5.FamilySide.ForestMore


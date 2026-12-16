import Cube5.FamilySideForest

namespace Cube5.FamilySide.Forest33
open Packed
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000



private def unit0 := stamp 4673901170185669839930 10966141106430367526404879171784278024 1208999606590924199559168 (by decide +kernel)
private def unit1 := stamp 3547473041198163 1339906685650165449918183429373952 151115727451828646838342 (by decide +kernel)
private def unit2 := stamp 287840337930323 9450752 386856262317213732552310784 (by decide +kernel)
private def unit3 := stamp 715715006109163772402781 991175045458938741687142318080 13310331445247994822522151370752 (by decide +kernel)
private def unit4 := stamp 7464639880161042817082 2535378647269158017577978431490 2379631111408439009920 (by decide +kernel)
private def unit5 := stamp 144955086035054862863845606 706152396281598078665623819659280384 167488490297659720380747670880264 (by decide +kernel)
private def unit6 := stamp 2258427691582547 18447325165621624832 1161928722115198976 (by decide +kernel)
private def unit7 := stamp 3397644212550739 79228169597814554479221014528 326816170371340462942112974848 (by decide +kernel)
private def unit8 := stamp 155693054715987 22517999009267728 20426010648208778934150496256 (by decide +kernel)
private def unit9 := stamp 9058031022034110389360 5483227905302528078040250505054257280 609185278541984046678016 (by decide +kernel)
private def unit10 := stamp 4111303503235155 112040030650571827421884616103952384 121694467595548034364374199042048 (by decide +kernel)
private def unit11 := stamp 9759745 18890042392230884278272 147573952589676412928 (by decide +kernel)
private def unit12 := stamp 13735937 25353012004564588029934064107520 20282409603651670423947251286016 (by decide +kernel)
private def unit13 := stamp 11092993 21760664753063325144711168 1267650600228229401496703205376 (by decide +kernel)
private def unit14 := stamp 1185793 576 38685626227668133590597632 (by decide +kernel)
private def unit15 := stamp 14321665 649037107316853453566329221021696 536870912 (by decide +kernel)
private def unit16 := stamp 1184769 544 38685626227668133590597632 (by decide +kernel)
private def unit17 := stamp 791553 96 38685626227668133590597632 (by decide +kernel)
private def unit18 := stamp 14296065 649037107316853453566312041153024 536870912 (by decide +kernel)
private def unit19 := stamp 4465665 17179869696 536870912 (by decide +kernel)
private def unit20 := stamp 9231361 1180627649514430267392 9223372036854775808 (by decide +kernel)
private def unit21 := stamp 7660545 432345564227567616 39614081257132168796771975168 (by decide +kernel)
private def unit22 := stamp 15774721 1329227995784915872903842244652433408 16 (by decide +kernel)
private def unit23 := stamp 9226241 1180592746617318146048 9223372036854775808 (by decide +kernel)
private def unit24 := stamp 7260161 37154696925806592 9223372036854775808 (by decide +kernel)
private def unit25 := stamp 7658497 324259173170675712 39614081257132168796771975168 (by decide +kernel)
private def unit26 := stamp 7527425 180143985094819840 39614081257132168796771975168 (by decide +kernel)
private def unit27 := stamp 15800321 1329227995784917053495427777691648000 16 (by decide +kernel)
private def unit28 := stamp 9221121 1180591655901783392256 16 (by decide +kernel)
private def unit29 := stamp 5390337 2199023321088 1024 (by decide +kernel)
private def unit30 := stamp 5545985 5497558138880 4951760157141521099596496896 (by decide +kernel)
private def unit31 := stamp 3957761 1107296256 72057594037927936 (by decide +kernel)
private def unit32 := stamp 8692737 73786978493861462016 1024 (by decide +kernel)
private def unit33 := stamp 8667137 73786976294838272000 1024 (by decide +kernel)
private def unit34 := stamp 5547009 6597069766656 4951760157141521099596496896 (by decide +kernel)
private def unit35 := stamp 5414913 3298534883328 4951760157141521099596496896 (by decide +kernel)
private def unit36 := stamp 5273601 1100585369600 72057594037927936 (by decide +kernel)
private def unit37 := stamp 5268481 1099545182208 72057594037927936 (by decide +kernel)
private def unit38 := stamp 11573249 309485009821345343602688000 8388608 (by decide +kernel)
private def unit39 := stamp 4886529 206158430208 2475880078570760549798248448 (by decide +kernel)
private def unit40 := stamp 4221953 4429185024 288230376151711744 (by decide +kernel)
private def unit41 := stamp 10094593 151115727451828646838276 16384 (by decide +kernel)
private def unit42 := stamp 14901249 10384594026554665078406061383221248 8388608 (by decide +kernel)
private def unit43 := stamp 14850049 10384593717069655257061267536347136 8388608 (by decide +kernel)
private def unit44 := stamp 5018625 412316860416 2475880078570760549798248448 (by decide +kernel)
private def unit45 := stamp 5017601 343597383680 2475880078570760549798248448 (by decide +kernel)
private def unit46 := stamp 4882433 141733920768 288230376151711744 (by decide +kernel)
private def unit47 := stamp 4877313 137573171200 288230376151711744 (by decide +kernel)
private def unit48 := stamp 10120193 151115727451828781056000 16384 (by decide +kernel)
private def unit49 := stamp 3540993 134217732 16384 (by decide +kernel)

private theorem tree0 {a : Marks} (h : Sparse a [5,6,9,34,109]) :
    Adapt a (lineMask [5,6,9,34,109]) 38685626227668134127468544 := by
  apply Adapt.pool h (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨tileList [unit14,unit15] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit16,unit15] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit17,unit15] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit17,unit18] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit17,unit19] (by decide +kernel), by decide +kernel⟩


private theorem tree1 {a : Marks} (h : Sparse a [50,55,70,57,58,45,120]) :
    Adapt a (lineMask [50,55,70,57,58,45,120]) 39614081266355540833626750992 := by
  apply Adapt.pool h (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨tileList [unit20,unit21,unit22] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit23,unit21,unit22] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit24,unit21,unit22] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit23,unit25,unit22] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit23,unit26,unit22] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit24,unit21,unit27] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit24,unit21,unit28] (by decide +kernel), by decide +kernel⟩


private theorem tree2 {a : Marks} (h : Sparse a [66,16,41,40,42,25,30]) :
    Adapt a (lineMask [66,16,41,40,42,25,30]) 4951760157213578693634425856 := by
  apply Adapt.pool h (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨tileList [unit29,unit30,unit31] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit32,unit30,unit31] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit33,unit30,unit31] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit33,unit34,unit31] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit33,unit35,unit31] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit33,unit34,unit36] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit33,unit34,unit37] (by decide +kernel), by decide +kernel⟩


private theorem tree3 {a : Marks} (h : Sparse a [113,38,88,36,37,27,32,2,77]) :
    Adapt a (lineMask [113,38,88,36,37,27,32,2,77]) 2475880078858990925958365184 := by
  apply Adapt.pool h (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨tileList [unit38,unit39,unit40,unit41] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit42,unit39,unit40,unit41] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit43,unit39,unit40,unit41] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit42,unit44,unit40,unit41] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit42,unit45,unit40,unit41] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit42,unit45,unit46,unit41] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit42,unit45,unit47,unit41] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit42,unit45,unit46,unit48] (by decide +kernel), by decide +kernel⟩
  · exact ⟨tileList [unit42,unit45,unit46,unit49] (by decide +kernel), by decide +kernel⟩


private theorem tree4 {a : Marks} (h : Sparse a [121]) :
    Adapt a (lineMask [121]) 0 := by
  apply Adapt.pool h (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact ⟨tileList [] (by decide +kernel), by decide +kernel⟩


/-- The pools have sizes 5, 7, 7, 9, 1. Each may contain one X,
    independently of every other pool. -/
def allowed : List Cell := [93,5,6,9,34,109,50,55,70,57,58,45,120,66,16,41,40,42,25,30,113,38,88,36,37,27,32,2,77,121]

structure Fits (a : Marks) : Prop where
  support : ∀ p, a p → p ∈ allowed
  part0 : Sparse a [5,6,9,34,109]
  part1 : Sparse a [50,55,70,57,58,45,120]
  part2 : Sparse a [66,16,41,40,42,25,30]
  part3 : Sparse a [113,38,88,36,37,27,32,2,77]
  part4 : Sparse a [121]

theorem safe {a : Marks} (ok : Fits a) : Safe a (On [33,31,124,0,62]) := by
  have base : Adapt a 17268930304166362139747198695106346394 324390980551446495426153915263694 := by
    refine Adapt.fixed (tileList [unit0,unit1,unit2,unit3,unit4,unit5,unit6,unit7,unit8,unit9,unit10,unit11,unit12,unit13] (by decide +kernel)) ?_
    intro p hit atk
    have away : ∀ z ∈ allowed, (17268930304166362139747198695106346394 : Nat).testBit z.val = false := by decide +kernel
    exact Bool.false_ne_true ((away p (ok.support p atk)).symm.trans hit)
  refine Adapt.safe (Adapt.join (Adapt.join (Adapt.join (Adapt.join (Adapt.join base (tree0 ok.part0) (by decide +kernel)) (tree1 ok.part1) (by decide +kernel)) (tree2 ok.part2) (by decide +kernel)) (tree3 ok.part3) (by decide +kernel)) (tree4 ok.part4) (by decide +kernel)) ?_ (by decide +kernel)
  intro p atk
  have apart : ∀ z ∈ allowed, z ∉ ([33,31,124,0,62] : List Cell) := by decide +kernel
  exact apart p (ok.support p atk)


end Cube5.FamilySide.Forest33


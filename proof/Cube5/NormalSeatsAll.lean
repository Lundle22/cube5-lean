import Cube5.NormalSeatsTargets
import Cube5.NormalSeatsDEFGHIQUCombined
import Cube5.NormalSeatsRAll
import Cube5.NormalSeatsSAll
import Cube5.NormalSeatsVAll

namespace Cube5.NormalSeats
open CenterPushN
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

private theorem finishOne {x y : Cell} {m : Nat} (ok : Secured x y m)
    (test : m ||| lineMask [x,y,91,62] ||| lineMask pieces = 2^125-1) :
    Done [x,y,62] := by
  have eq : On [91,x,y,62] = On [x,y,91,62] := by
    funext i
    simp [On,or_left_comm,or_comm,or_assoc]
  unfold Done base
  rw [eq]
  exact NetStamp.Single.safe ok (by simp [pieces]) test

theorem row0 : RowOk 0 targets0 :=
  rowNil

theorem final_1_5 : Done [1,5,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_1_5 (NetStamp.Single.combine firect_1_5 girect_1_5)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_5 iirect_1_5) (NetStamp.Single.combine qirect_1_5 rirect_1_5))) (by decide +kernel)
theorem final_1_6 : Done [1,6,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_1_6 firect_1_6) (NetStamp.Single.combine girect_1_6 hirect_1_6)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_6 qirect_1_6) (NetStamp.Single.combine rirect_1_6 (NetStamp.Single.combine sirect_1_6 uirect_1_6)))) (by decide +kernel)
theorem final_1_7 : Done [1,7,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_7 eirect_1_7) (NetStamp.Single.combine firect_1_7 girect_1_7)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_7 iirect_1_7) (NetStamp.Single.combine qirect_1_7 (NetStamp.Single.combine rirect_1_7 sirect_1_7)))) (by decide +kernel)
theorem final_1_9 : Done [1,9,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_1_9 firect_1_9) (NetStamp.Single.combine girect_1_9 hirect_1_9)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_9 qirect_1_9) (NetStamp.Single.combine rirect_1_9 sirect_1_9))) (by decide +kernel)
theorem final_1_10 : Done [1,10,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_10 eirect_1_10) (NetStamp.Single.combine firect_1_10 girect_1_10)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_10 iirect_1_10) (NetStamp.Single.combine qirect_1_10 (NetStamp.Single.combine rirect_1_10 sirect_1_10)))) (by decide +kernel)
theorem final_1_11 : Done [1,11,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_11 eirect_1_11) (NetStamp.Single.combine firect_1_11 girect_1_11)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_11 iirect_1_11) (NetStamp.Single.combine qirect_1_11 (NetStamp.Single.combine rirect_1_11 sirect_1_11)))) (by decide +kernel)
theorem final_1_12 : Done [1,12,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_12 eirect_1_12) (NetStamp.Single.combine firect_1_12 girect_1_12)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_12 iirect_1_12) (NetStamp.Single.combine qirect_1_12 rirect_1_12))) (by decide +kernel)
theorem final_1_13 : Done [1,13,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_13 eirect_1_13) (NetStamp.Single.combine firect_1_13 girect_1_13)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_13 iirect_1_13) (NetStamp.Single.combine qirect_1_13 rirect_1_13))) (by decide +kernel)
theorem final_1_14 : Done [1,14,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine firect_1_14 girect_1_14) (NetStamp.Single.combine hirect_1_14 iirect_1_14)) (NetStamp.Single.combine (NetStamp.Single.combine qirect_1_14 rirect_1_14) (NetStamp.Single.combine sirect_1_14 uirect_1_14))) (by decide +kernel)
theorem final_1_15 : Done [1,15,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine girect_1_15 (NetStamp.Single.combine hirect_1_15 iirect_1_15)) (NetStamp.Single.combine (NetStamp.Single.combine qirect_1_15 rirect_1_15) (NetStamp.Single.combine sirect_1_15 uirect_1_15))) (by decide +kernel)
theorem final_1_16 : Done [1,16,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_1_16 firect_1_16) (NetStamp.Single.combine girect_1_16 hirect_1_16)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_16 qirect_1_16) (NetStamp.Single.combine rirect_1_16 (NetStamp.Single.combine sirect_1_16 uirect_1_16)))) (by decide +kernel)
theorem final_1_17 : Done [1,17,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_1_17 firect_1_17) (NetStamp.Single.combine girect_1_17 hirect_1_17)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_17 qirect_1_17) (NetStamp.Single.combine rirect_1_17 sirect_1_17))) (by decide +kernel)
theorem final_1_18 : Done [1,18,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_18 firect_1_18) (NetStamp.Single.combine girect_1_18 hirect_1_18)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_18 qirect_1_18) (NetStamp.Single.combine rirect_1_18 sirect_1_18))) (by decide +kernel)
theorem final_1_19 : Done [1,19,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_19 (NetStamp.Single.combine iirect_1_19 qirect_1_19)) (NetStamp.Single.combine rirect_1_19 (NetStamp.Single.combine sirect_1_19 uirect_1_19))) (by decide +kernel)
theorem final_1_20 : Done [1,20,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_1_20 firect_1_20) (NetStamp.Single.combine girect_1_20 hirect_1_20)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_20 qirect_1_20) (NetStamp.Single.combine rirect_1_20 (NetStamp.Single.combine sirect_1_20 uirect_1_20)))) (by decide +kernel)
theorem final_1_21 : Done [1,21,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_21 eirect_1_21) (NetStamp.Single.combine firect_1_21 (NetStamp.Single.combine girect_1_21 hirect_1_21))) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_21 qirect_1_21) (NetStamp.Single.combine rirect_1_21 (NetStamp.Single.combine sirect_1_21 uirect_1_21)))) (by decide +kernel)
theorem final_1_22 : Done [1,22,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_1_22 firect_1_22) (NetStamp.Single.combine girect_1_22 hirect_1_22)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_22 qirect_1_22) (NetStamp.Single.combine rirect_1_22 sirect_1_22))) (by decide +kernel)
theorem final_1_23 : Done [1,23,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_23 eirect_1_23) (NetStamp.Single.combine firect_1_23 (NetStamp.Single.combine girect_1_23 hirect_1_23))) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_23 qirect_1_23) (NetStamp.Single.combine rirect_1_23 (NetStamp.Single.combine sirect_1_23 uirect_1_23)))) (by decide +kernel)
theorem final_1_35 : Done [1,35,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_1_35 firect_1_35) (NetStamp.Single.combine girect_1_35 hirect_1_35)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_35 qirect_1_35) (NetStamp.Single.combine rirect_1_35 sirect_1_35))) (by decide +kernel)
theorem final_1_36 : Done [1,36,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_36 eirect_1_36) (NetStamp.Single.combine firect_1_36 girect_1_36)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_36 iirect_1_36) (NetStamp.Single.combine qirect_1_36 rirect_1_36))) (by decide +kernel)
theorem final_1_37 : Done [1,37,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_37 eirect_1_37) (NetStamp.Single.combine firect_1_37 girect_1_37)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_37 iirect_1_37) (NetStamp.Single.combine qirect_1_37 rirect_1_37))) (by decide +kernel)
theorem final_1_38 : Done [1,38,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_38 eirect_1_38) (NetStamp.Single.combine firect_1_38 girect_1_38)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_38 iirect_1_38) (NetStamp.Single.combine qirect_1_38 (NetStamp.Single.combine rirect_1_38 sirect_1_38)))) (by decide +kernel)
theorem final_1_39 : Done [1,39,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_1_39 firect_1_39) (NetStamp.Single.combine girect_1_39 hirect_1_39)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_39 qirect_1_39) (NetStamp.Single.combine rirect_1_39 sirect_1_39))) (by decide +kernel)
theorem final_1_41 : Done [1,41,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_1_41 firect_1_41) (NetStamp.Single.combine girect_1_41 hirect_1_41)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_41 qirect_1_41) (NetStamp.Single.combine rirect_1_41 (NetStamp.Single.combine sirect_1_41 uirect_1_41)))) (by decide +kernel)
theorem final_1_43 : Done [1,43,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_1_43 firect_1_43) (NetStamp.Single.combine girect_1_43 hirect_1_43)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_43 qirect_1_43) (NetStamp.Single.combine rirect_1_43 sirect_1_43))) (by decide +kernel)
theorem final_1_44 : Done [1,44,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_1_44 (NetStamp.Single.combine firect_1_44 girect_1_44)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_44 iirect_1_44) (NetStamp.Single.combine qirect_1_44 rirect_1_44))) (by decide +kernel)
theorem final_1_46 : Done [1,46,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_46 eirect_1_46) (NetStamp.Single.combine firect_1_46 girect_1_46)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_46 iirect_1_46) (NetStamp.Single.combine qirect_1_46 rirect_1_46))) (by decide +kernel)
theorem final_1_49 : Done [1,49,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_1_49 firect_1_49) (NetStamp.Single.combine girect_1_49 hirect_1_49)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_49 qirect_1_49) (NetStamp.Single.combine rirect_1_49 sirect_1_49))) (by decide +kernel)
theorem final_1_61 : Done [1,61,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine firect_1_61 (NetStamp.Single.combine girect_1_61 hirect_1_61)) (NetStamp.Single.combine iirect_1_61 (NetStamp.Single.combine sirect_1_61 virect_1_61))) (by decide +kernel)
theorem final_1_63 : Done [1,63,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_1_63 (NetStamp.Single.combine firect_1_63 girect_1_63)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_63 iirect_1_63) (NetStamp.Single.combine qirect_1_63 rirect_1_63))) (by decide +kernel)
theorem final_1_65 : Done [1,65,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_1_65 firect_1_65) (NetStamp.Single.combine girect_1_65 hirect_1_65)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_65 qirect_1_65) (NetStamp.Single.combine rirect_1_65 sirect_1_65))) (by decide +kernel)
theorem final_1_66 : Done [1,66,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_66 eirect_1_66) (NetStamp.Single.combine firect_1_66 girect_1_66)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_66 iirect_1_66) (NetStamp.Single.combine qirect_1_66 (NetStamp.Single.combine rirect_1_66 sirect_1_66)))) (by decide +kernel)
theorem final_1_67 : Done [1,67,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_1_67 firect_1_67) (NetStamp.Single.combine girect_1_67 hirect_1_67)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_67 qirect_1_67) (NetStamp.Single.combine rirect_1_67 (NetStamp.Single.combine sirect_1_67 uirect_1_67)))) (by decide +kernel)
theorem final_1_68 : Done [1,68,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_68 eirect_1_68) (NetStamp.Single.combine firect_1_68 girect_1_68)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_68 iirect_1_68) (NetStamp.Single.combine qirect_1_68 rirect_1_68))) (by decide +kernel)
theorem final_1_69 : Done [1,69,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_1_69 firect_1_69) (NetStamp.Single.combine girect_1_69 hirect_1_69)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_69 qirect_1_69) (NetStamp.Single.combine rirect_1_69 (NetStamp.Single.combine sirect_1_69 uirect_1_69)))) (by decide +kernel)
theorem final_1_71 : Done [1,71,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_71 eirect_1_71) (NetStamp.Single.combine firect_1_71 girect_1_71)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_71 iirect_1_71) (NetStamp.Single.combine qirect_1_71 (NetStamp.Single.combine rirect_1_71 sirect_1_71)))) (by decide +kernel)
theorem final_1_72 : Done [1,72,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_72 eirect_1_72) (NetStamp.Single.combine firect_1_72 girect_1_72)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_72 iirect_1_72) (NetStamp.Single.combine qirect_1_72 rirect_1_72))) (by decide +kernel)
theorem final_1_73 : Done [1,73,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_73 eirect_1_73) (NetStamp.Single.combine firect_1_73 girect_1_73)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_73 iirect_1_73) (NetStamp.Single.combine qirect_1_73 (NetStamp.Single.combine rirect_1_73 sirect_1_73)))) (by decide +kernel)
theorem final_1_74 : Done [1,74,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine firect_1_74 (NetStamp.Single.combine girect_1_74 hirect_1_74)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_74 qirect_1_74) (NetStamp.Single.combine rirect_1_74 sirect_1_74))) (by decide +kernel)
theorem final_1_96 : Done [1,96,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_96 eirect_1_96) (NetStamp.Single.combine firect_1_96 (NetStamp.Single.combine girect_1_96 hirect_1_96))) (NetStamp.Single.combine (NetStamp.Single.combine iirect_1_96 qirect_1_96) (NetStamp.Single.combine rirect_1_96 (NetStamp.Single.combine sirect_1_96 uirect_1_96)))) (by decide +kernel)
theorem final_1_98 : Done [1,98,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_1_98 eirect_1_98) (NetStamp.Single.combine firect_1_98 girect_1_98)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_1_98 iirect_1_98) (NetStamp.Single.combine qirect_1_98 (NetStamp.Single.combine rirect_1_98 sirect_1_98)))) (by decide +kernel)
theorem final_1_99 : Done [1,99,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine girect_1_99 (NetStamp.Single.combine hirect_1_99 iirect_1_99)) (NetStamp.Single.combine (NetStamp.Single.combine qirect_1_99 rirect_1_99) (NetStamp.Single.combine sirect_1_99 uirect_1_99))) (by decide +kernel)
theorem row1 : RowOk 1 targets1 :=
  (attach final_1_5 (attach final_1_6 (attach final_1_7 (attach defghiquDone_1_8 (attach final_1_9 (attach final_1_10 (attach final_1_11 (attach final_1_12 (attach final_1_13 (attach final_1_14 (attach final_1_15 (attach final_1_16 (attach final_1_17 (attach final_1_18 (attach final_1_19 (attach final_1_20 (attach final_1_21 (attach final_1_22 (attach final_1_23 (attach final_1_35 (attach final_1_36 (attach final_1_37 (attach final_1_38 (attach final_1_39 (attach final_1_41 (attach final_1_43 (attach final_1_44 (attach final_1_46 (attach defghiquDone_1_48 (attach final_1_49 (attach final_1_61 (attach final_1_63 (attach final_1_65 (attach final_1_66 (attach final_1_67 (attach final_1_68 (attach final_1_69 (attach final_1_71 (attach final_1_72 (attach final_1_73 (attach final_1_74 (attach final_1_96 (attach final_1_98 (attach final_1_99 (attach defghiquDone_1_120 rowNil)))))))))))))))))))))))))))))))))))))))))))))

theorem final_2_7 : Done [2,7,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_2_7 (NetStamp.Single.combine eirect_2_7 firect_2_7)) (NetStamp.Single.combine (NetStamp.Single.combine girect_2_7 hirect_2_7) (NetStamp.Single.combine iirect_2_7 rirect_2_7))) (by decide +kernel)
theorem final_2_10 : Done [2,10,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_2_10 eirect_2_10) (NetStamp.Single.combine firect_2_10 girect_2_10)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_2_10 iirect_2_10) (NetStamp.Single.combine qirect_2_10 (NetStamp.Single.combine rirect_2_10 sirect_2_10)))) (by decide +kernel)
theorem final_2_11 : Done [2,11,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_2_11 (NetStamp.Single.combine eirect_2_11 firect_2_11)) (NetStamp.Single.combine (NetStamp.Single.combine girect_2_11 hirect_2_11) (NetStamp.Single.combine qirect_2_11 rirect_2_11))) (by decide +kernel)
theorem final_2_12 : Done [2,12,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_2_12 (NetStamp.Single.combine eirect_2_12 firect_2_12)) (NetStamp.Single.combine (NetStamp.Single.combine girect_2_12 hirect_2_12) (NetStamp.Single.combine qirect_2_12 rirect_2_12))) (by decide +kernel)
theorem final_2_14 : Done [2,14,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_2_14 eirect_2_14) (NetStamp.Single.combine firect_2_14 girect_2_14)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_2_14 iirect_2_14) (NetStamp.Single.combine qirect_2_14 rirect_2_14))) (by decide +kernel)
theorem final_2_16 : Done [2,16,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_2_16 eirect_2_16) (NetStamp.Single.combine firect_2_16 girect_2_16)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_2_16 iirect_2_16) (NetStamp.Single.combine qirect_2_16 (NetStamp.Single.combine rirect_2_16 sirect_2_16)))) (by decide +kernel)
theorem final_2_17 : Done [2,17,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_2_17 (NetStamp.Single.combine eirect_2_17 firect_2_17)) (NetStamp.Single.combine (NetStamp.Single.combine girect_2_17 hirect_2_17) (NetStamp.Single.combine iirect_2_17 rirect_2_17))) (by decide +kernel)
theorem final_2_18 : Done [2,18,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_2_18 (NetStamp.Single.combine eirect_2_18 firect_2_18)) (NetStamp.Single.combine (NetStamp.Single.combine girect_2_18 hirect_2_18) (NetStamp.Single.combine qirect_2_18 rirect_2_18))) (by decide +kernel)
theorem final_2_20 : Done [2,20,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_2_20 eirect_2_20) (NetStamp.Single.combine firect_2_20 girect_2_20)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_2_20 iirect_2_20) (NetStamp.Single.combine rirect_2_20 sirect_2_20))) (by decide +kernel)
theorem final_2_21 : Done [2,21,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_2_21 firect_2_21) (NetStamp.Single.combine girect_2_21 hirect_2_21)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_2_21 qirect_2_21) (NetStamp.Single.combine rirect_2_21 sirect_2_21))) (by decide +kernel)
theorem final_2_23 : Done [2,23,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_2_23 eirect_2_23) (NetStamp.Single.combine firect_2_23 girect_2_23)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_2_23 iirect_2_23) (NetStamp.Single.combine qirect_2_23 (NetStamp.Single.combine rirect_2_23 sirect_2_23)))) (by decide +kernel)
theorem final_2_32 : Done [2,32,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_2_32 (NetStamp.Single.combine eirect_2_32 firect_2_32)) (NetStamp.Single.combine (NetStamp.Single.combine girect_2_32 hirect_2_32) (NetStamp.Single.combine iirect_2_32 virect_2_32))) (by decide +kernel)
theorem final_2_41 : Done [2,41,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_2_41 eirect_2_41) (NetStamp.Single.combine firect_2_41 girect_2_41)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_2_41 iirect_2_41) (NetStamp.Single.combine rirect_2_41 sirect_2_41))) (by decide +kernel)
theorem final_2_49 : Done [2,49,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_2_49 (NetStamp.Single.combine eirect_2_49 firect_2_49)) (NetStamp.Single.combine (NetStamp.Single.combine girect_2_49 hirect_2_49) (NetStamp.Single.combine qirect_2_49 rirect_2_49))) (by decide +kernel)
theorem final_2_61 : Done [2,61,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_2_61 firect_2_61) (NetStamp.Single.combine girect_2_61 hirect_2_61)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_2_61 qirect_2_61) (NetStamp.Single.combine rirect_2_61 sirect_2_61))) (by decide +kernel)
theorem final_2_71 : Done [2,71,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_2_71 (NetStamp.Single.combine eirect_2_71 firect_2_71)) (NetStamp.Single.combine (NetStamp.Single.combine girect_2_71 hirect_2_71) (NetStamp.Single.combine qirect_2_71 rirect_2_71))) (by decide +kernel)
theorem final_2_73 : Done [2,73,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_2_73 (NetStamp.Single.combine eirect_2_73 firect_2_73)) (NetStamp.Single.combine (NetStamp.Single.combine girect_2_73 hirect_2_73) (NetStamp.Single.combine iirect_2_73 rirect_2_73))) (by decide +kernel)
theorem final_2_74 : Done [2,74,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_2_74 (NetStamp.Single.combine firect_2_74 girect_2_74)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_2_74 iirect_2_74) (NetStamp.Single.combine qirect_2_74 rirect_2_74))) (by decide +kernel)
theorem final_2_83 : Done [2,83,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_2_83 (NetStamp.Single.combine eirect_2_83 firect_2_83)) (NetStamp.Single.combine girect_2_83 (NetStamp.Single.combine hirect_2_83 rirect_2_83))) (by decide +kernel)
theorem final_2_86 : Done [2,86,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_2_86 eirect_2_86) (NetStamp.Single.combine firect_2_86 girect_2_86)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_2_86 iirect_2_86) (NetStamp.Single.combine qirect_2_86 rirect_2_86))) (by decide +kernel)
theorem final_2_87 : Done [2,87,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_2_87 (NetStamp.Single.combine eirect_2_87 firect_2_87)) (NetStamp.Single.combine (NetStamp.Single.combine girect_2_87 hirect_2_87) (NetStamp.Single.combine iirect_2_87 rirect_2_87))) (by decide +kernel)
theorem final_2_92 : Done [2,92,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_2_92 (NetStamp.Single.combine eirect_2_92 firect_2_92)) (NetStamp.Single.combine (NetStamp.Single.combine girect_2_92 hirect_2_92) (NetStamp.Single.combine iirect_2_92 virect_2_92))) (by decide +kernel)
theorem final_2_96 : Done [2,96,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_2_96 eirect_2_96) (NetStamp.Single.combine firect_2_96 girect_2_96)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_2_96 iirect_2_96) (NetStamp.Single.combine qirect_2_96 (NetStamp.Single.combine rirect_2_96 sirect_2_96)))) (by decide +kernel)
theorem final_2_99 : Done [2,99,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine firect_2_99 (NetStamp.Single.combine girect_2_99 hirect_2_99)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_2_99 qirect_2_99) (NetStamp.Single.combine rirect_2_99 sirect_2_99))) (by decide +kernel)
theorem row2 : RowOk 2 targets2 :=
  (attach defghiquDone_2_6 (attach final_2_7 (attach defghiquDone_2_8 (attach final_2_10 (attach final_2_11 (attach final_2_12 (attach defghiquDone_2_13 (attach final_2_14 (attach final_2_16 (attach final_2_17 (attach final_2_18 (attach final_2_20 (attach final_2_21 (attach defghiquDone_2_22 (attach final_2_23 (attach final_2_32 (attach defghiquDone_2_35 (attach defghiquDone_2_36 (attach defghiquDone_2_37 (attach defghiquDone_2_38 (attach defghiquDone_2_39 (attach final_2_41 (attach defghiquDone_2_44 (attach defghiquDone_2_46 (attach defghiquDone_2_48 (attach final_2_49 (attach final_2_61 (attach defghiquDone_2_63 (attach final_2_71 (attach defghiquDone_2_72 (attach final_2_73 (attach final_2_74 (attach final_2_83 (attach defghiquDone_2_85 (attach final_2_86 (attach final_2_87 (attach defghiquDone_2_88 (attach defghiquDone_2_89 (attach final_2_92 (attach final_2_96 (attach defghiquDone_2_98 (attach final_2_99 (attach defghiquDone_2_120 rowNil)))))))))))))))))))))))))))))))))))))))))))

theorem final_3_15 : Done [3,15,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_3_15 (NetStamp.Single.combine firect_3_15 girect_3_15)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_3_15 iirect_3_15) (NetStamp.Single.combine qirect_3_15 rirect_3_15))) (by decide +kernel)
theorem final_3_20 : Done [3,20,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_3_20 eirect_3_20) (NetStamp.Single.combine firect_3_20 girect_3_20)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_3_20 iirect_3_20) (NetStamp.Single.combine rirect_3_20 sirect_3_20))) (by decide +kernel)
theorem final_3_21 : Done [3,21,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_3_21 (NetStamp.Single.combine firect_3_21 girect_3_21)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_3_21 iirect_3_21) (NetStamp.Single.combine qirect_3_21 rirect_3_21))) (by decide +kernel)
theorem final_3_22 : Done [3,22,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_3_22 eirect_3_22) (NetStamp.Single.combine firect_3_22 girect_3_22)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_3_22 iirect_3_22) (NetStamp.Single.combine qirect_3_22 rirect_3_22))) (by decide +kernel)
theorem final_3_61 : Done [3,61,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_3_61 (NetStamp.Single.combine eirect_3_61 firect_3_61)) (NetStamp.Single.combine (NetStamp.Single.combine girect_3_61 hirect_3_61) (NetStamp.Single.combine rirect_3_61 sirect_3_61))) (by decide +kernel)
theorem final_3_99 : Done [3,99,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_3_99 eirect_3_99) (NetStamp.Single.combine firect_3_99 girect_3_99)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_3_99 iirect_3_99) (NetStamp.Single.combine qirect_3_99 rirect_3_99))) (by decide +kernel)
theorem row3 : RowOk 3 targets3 :=
  (attach defghiquDone_3_5 (attach defghiquDone_3_6 (attach defghiquDone_3_7 (attach defghiquDone_3_8 (attach defghiquDone_3_9 (attach defghiquDone_3_10 (attach defghiquDone_3_11 (attach defghiquDone_3_12 (attach defghiquDone_3_13 (attach defghiquDone_3_14 (attach final_3_15 (attach defghiquDone_3_16 (attach defghiquDone_3_17 (attach defghiquDone_3_18 (attach final_3_20 (attach final_3_21 (attach final_3_22 (attach defghiquDone_3_23 (attach defghiquDone_3_46 (attach defghiquDone_3_48 (attach defghiquDone_3_49 (attach defghiquDone_3_55 (attach defghiquDone_3_56 (attach defghiquDone_3_57 (attach defghiquDone_3_58 (attach defghiquDone_3_59 (attach final_3_61 (attach defghiquDone_3_63 (attach defghiquDone_3_71 (attach defghiquDone_3_72 (attach defghiquDone_3_73 (attach defghiquDone_3_74 (attach defghiquDone_3_81 (attach defghiquDone_3_83 (attach defghiquDone_3_84 (attach defghiquDone_3_85 (attach defghiquDone_3_86 (attach defghiquDone_3_87 (attach defghiquDone_3_88 (attach defghiquDone_3_89 (attach defghiquDone_3_96 (attach defghiquDone_3_98 (attach final_3_99 (attach defghiquDone_3_120 rowNil))))))))))))))))))))))))))))))))))))))))))))

theorem row4 : RowOk 4 targets4 :=
  rowNil

theorem final_5_10 : Done [5,10,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_5_10 (NetStamp.Single.combine eirect_5_10 firect_5_10)) (NetStamp.Single.combine (NetStamp.Single.combine girect_5_10 hirect_5_10) (NetStamp.Single.combine qirect_5_10 rirect_5_10))) (by decide +kernel)
theorem final_5_15 : Done [5,15,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_15 eirect_5_15) (NetStamp.Single.combine firect_5_15 girect_5_15)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_15 iirect_5_15) (NetStamp.Single.combine qirect_5_15 rirect_5_15))) (by decide +kernel)
theorem final_5_20 : Done [5,20,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_5_20 firect_5_20) (NetStamp.Single.combine girect_5_20 hirect_5_20)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_5_20 qirect_5_20) (NetStamp.Single.combine rirect_5_20 sirect_5_20))) (by decide +kernel)
theorem final_5_31 : Done [5,31,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_31 eirect_5_31) (NetStamp.Single.combine firect_5_31 girect_5_31)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_31 iirect_5_31) (NetStamp.Single.combine qirect_5_31 rirect_5_31))) (by decide +kernel)
theorem final_5_36 : Done [5,36,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_5_36 (NetStamp.Single.combine eirect_5_36 firect_5_36)) (NetStamp.Single.combine (NetStamp.Single.combine girect_5_36 hirect_5_36) (NetStamp.Single.combine qirect_5_36 rirect_5_36))) (by decide +kernel)
theorem final_5_38 : Done [5,38,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_5_38 (NetStamp.Single.combine eirect_5_38 firect_5_38)) (NetStamp.Single.combine (NetStamp.Single.combine girect_5_38 hirect_5_38) (NetStamp.Single.combine iirect_5_38 rirect_5_38))) (by decide +kernel)
theorem final_5_41 : Done [5,41,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_41 eirect_5_41) (NetStamp.Single.combine firect_5_41 girect_5_41)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_41 iirect_5_41) (NetStamp.Single.combine qirect_5_41 rirect_5_41))) (by decide +kernel)
theorem final_5_43 : Done [5,43,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_5_43 (NetStamp.Single.combine eirect_5_43 firect_5_43)) (NetStamp.Single.combine (NetStamp.Single.combine girect_5_43 iirect_5_43) (NetStamp.Single.combine qirect_5_43 sirect_5_43))) (by decide +kernel)
theorem final_5_50 : Done [5,50,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_50 eirect_5_50) (NetStamp.Single.combine firect_5_50 girect_5_50)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_50 iirect_5_50) (NetStamp.Single.combine qirect_5_50 rirect_5_50))) (by decide +kernel)
theorem final_5_52 : Done [5,52,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_52 eirect_5_52) (NetStamp.Single.combine firect_5_52 girect_5_52)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_52 iirect_5_52) (NetStamp.Single.combine qirect_5_52 sirect_5_52))) (by decide +kernel)
theorem final_5_57 : Done [5,57,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_57 eirect_5_57) (NetStamp.Single.combine firect_5_57 girect_5_57)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_57 iirect_5_57) (NetStamp.Single.combine qirect_5_57 rirect_5_57))) (by decide +kernel)
theorem final_5_67 : Done [5,67,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_67 eirect_5_67) (NetStamp.Single.combine firect_5_67 girect_5_67)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_67 iirect_5_67) (NetStamp.Single.combine qirect_5_67 rirect_5_67))) (by decide +kernel)
theorem final_5_71 : Done [5,71,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_71 eirect_5_71) (NetStamp.Single.combine firect_5_71 girect_5_71)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_71 iirect_5_71) (NetStamp.Single.combine qirect_5_71 rirect_5_71))) (by decide +kernel)
theorem final_5_72 : Done [5,72,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_72 eirect_5_72) (NetStamp.Single.combine firect_5_72 girect_5_72)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_72 iirect_5_72) (NetStamp.Single.combine qirect_5_72 sirect_5_72))) (by decide +kernel)
theorem final_5_73 : Done [5,73,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_5_73 (NetStamp.Single.combine eirect_5_73 firect_5_73)) (NetStamp.Single.combine girect_5_73 (NetStamp.Single.combine hirect_5_73 rirect_5_73))) (by decide +kernel)
theorem final_5_74 : Done [5,74,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_5_74 (NetStamp.Single.combine eirect_5_74 firect_5_74)) (NetStamp.Single.combine (NetStamp.Single.combine girect_5_74 hirect_5_74) (NetStamp.Single.combine qirect_5_74 rirect_5_74))) (by decide +kernel)
theorem final_5_76 : Done [5,76,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_76 eirect_5_76) (NetStamp.Single.combine firect_5_76 girect_5_76)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_76 iirect_5_76) (NetStamp.Single.combine qirect_5_76 (NetStamp.Single.combine rirect_5_76 sirect_5_76)))) (by decide +kernel)
theorem final_5_81 : Done [5,81,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_81 eirect_5_81) (NetStamp.Single.combine firect_5_81 girect_5_81)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_81 iirect_5_81) (NetStamp.Single.combine qirect_5_81 (NetStamp.Single.combine rirect_5_81 sirect_5_81)))) (by decide +kernel)
theorem final_5_83 : Done [5,83,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_83 eirect_5_83) (NetStamp.Single.combine firect_5_83 girect_5_83)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_83 iirect_5_83) (NetStamp.Single.combine qirect_5_83 sirect_5_83))) (by decide +kernel)
theorem final_5_86 : Done [5,86,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_86 eirect_5_86) (NetStamp.Single.combine firect_5_86 girect_5_86)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_86 iirect_5_86) (NetStamp.Single.combine qirect_5_86 rirect_5_86))) (by decide +kernel)
theorem final_5_89 : Done [5,89,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_5_89 (NetStamp.Single.combine eirect_5_89 firect_5_89)) (NetStamp.Single.combine (NetStamp.Single.combine girect_5_89 hirect_5_89) (NetStamp.Single.combine qirect_5_89 rirect_5_89))) (by decide +kernel)
theorem final_5_93 : Done [5,93,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_93 eirect_5_93) (NetStamp.Single.combine firect_5_93 girect_5_93)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_93 iirect_5_93) (NetStamp.Single.combine qirect_5_93 rirect_5_93))) (by decide +kernel)
theorem final_5_96 : Done [5,96,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_96 eirect_5_96) (NetStamp.Single.combine firect_5_96 girect_5_96)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_96 iirect_5_96) (NetStamp.Single.combine qirect_5_96 rirect_5_96))) (by decide +kernel)
theorem final_5_98 : Done [5,98,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_5_98 (NetStamp.Single.combine eirect_5_98 firect_5_98)) (NetStamp.Single.combine (NetStamp.Single.combine girect_5_98 hirect_5_98) (NetStamp.Single.combine iirect_5_98 rirect_5_98))) (by decide +kernel)
theorem final_5_99 : Done [5,99,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_5_99 firect_5_99) (NetStamp.Single.combine girect_5_99 hirect_5_99)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_5_99 qirect_5_99) (NetStamp.Single.combine rirect_5_99 sirect_5_99))) (by decide +kernel)
theorem final_5_100 : Done [5,100,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_5_100 firect_5_100) (NetStamp.Single.combine girect_5_100 hirect_5_100)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_5_100 qirect_5_100) (NetStamp.Single.combine rirect_5_100 sirect_5_100))) (by decide +kernel)
theorem final_5_102 : Done [5,102,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_102 eirect_5_102) (NetStamp.Single.combine firect_5_102 girect_5_102)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_102 iirect_5_102) (NetStamp.Single.combine qirect_5_102 rirect_5_102))) (by decide +kernel)
theorem final_5_109 : Done [5,109,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_5_109 firect_5_109) (NetStamp.Single.combine girect_5_109 hirect_5_109)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_5_109 qirect_5_109) (NetStamp.Single.combine rirect_5_109 sirect_5_109))) (by decide +kernel)
theorem final_5_111 : Done [5,111,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_111 eirect_5_111) (NetStamp.Single.combine firect_5_111 girect_5_111)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_111 iirect_5_111) (NetStamp.Single.combine qirect_5_111 rirect_5_111))) (by decide +kernel)
theorem final_5_114 : Done [5,114,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_114 eirect_5_114) (NetStamp.Single.combine firect_5_114 girect_5_114)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_114 iirect_5_114) (NetStamp.Single.combine qirect_5_114 rirect_5_114))) (by decide +kernel)
theorem final_5_118 : Done [5,118,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_118 eirect_5_118) (NetStamp.Single.combine firect_5_118 girect_5_118)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_118 iirect_5_118) (NetStamp.Single.combine qirect_5_118 sirect_5_118))) (by decide +kernel)
theorem final_5_119 : Done [5,119,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_5_119 eirect_5_119) (NetStamp.Single.combine firect_5_119 girect_5_119)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_5_119 iirect_5_119) (NetStamp.Single.combine qirect_5_119 (NetStamp.Single.combine rirect_5_119 sirect_5_119)))) (by decide +kernel)
theorem final_5_124 : Done [5,124,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_5_124 firect_5_124) (NetStamp.Single.combine girect_5_124 hirect_5_124)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_5_124 qirect_5_124) (NetStamp.Single.combine rirect_5_124 sirect_5_124))) (by decide +kernel)
theorem row5 : RowOk 5 targets5 :=
  (attach defghiquDone_5_6 (attach defghiquDone_5_7 (attach defghiquDone_5_8 (attach final_5_10 (attach defghiquDone_5_11 (attach defghiquDone_5_12 (attach defghiquDone_5_13 (attach final_5_15 (attach defghiquDone_5_16 (attach defghiquDone_5_17 (attach defghiquDone_5_18 (attach final_5_20 (attach defghiquDone_5_22 (attach defghiquDone_5_23 (attach defghiquDone_5_26 (attach defghiquDone_5_28 (attach final_5_31 (attach final_5_36 (attach final_5_38 (attach defghiquDone_5_39 (attach final_5_41 (attach final_5_43 (attach defghiquDone_5_44 (attach defghiquDone_5_45 (attach defghiquDone_5_46 (attach defghiquDone_5_48 (attach defghiquDone_5_49 (attach final_5_50 (attach defghiquDone_5_51 (attach final_5_52 (attach defghiquDone_5_53 (attach defghiquDone_5_56 (attach final_5_57 (attach defghiquDone_5_58 (attach defghiquDone_5_59 (attach defghiquDone_5_61 (attach defghiquDone_5_63 (attach defghiquDone_5_66 (attach final_5_67 (attach defghiquDone_5_68 (attach defghiquDone_5_69 (attach final_5_71 (attach final_5_72 (attach final_5_73 (attach final_5_74 (attach final_5_76 (attach defghiquDone_5_78 (attach final_5_81 (attach final_5_83 (attach defghiquDone_5_84 (attach final_5_86 (attach defghiquDone_5_88 (attach final_5_89 (attach defghiquDone_5_92 (attach final_5_93 (attach final_5_96 (attach final_5_98 (attach final_5_99 (attach final_5_100 (attach final_5_102 (attach defghiquDone_5_106 (attach defghiquDone_5_108 (attach final_5_109 (attach final_5_111 (attach defghiquDone_5_112 (attach defghiquDone_5_113 (attach final_5_114 (attach defghiquDone_5_116 (attach final_5_118 (attach final_5_119 (attach defghiquDone_5_120 (attach final_5_124 rowNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem final_6_10 : Done [6,10,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_6_10 eirect_6_10) (NetStamp.Single.combine firect_6_10 girect_6_10)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_6_10 iirect_6_10) (NetStamp.Single.combine qirect_6_10 rirect_6_10))) (by decide +kernel)
theorem final_6_20 : Done [6,20,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_6_20 eirect_6_20) (NetStamp.Single.combine firect_6_20 girect_6_20)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_6_20 qirect_6_20) (NetStamp.Single.combine rirect_6_20 sirect_6_20))) (by decide +kernel)
theorem final_6_31 : Done [6,31,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_6_31 eirect_6_31) (NetStamp.Single.combine firect_6_31 girect_6_31)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_6_31 qirect_6_31) (NetStamp.Single.combine rirect_6_31 sirect_6_31))) (by decide +kernel)
theorem final_6_43 : Done [6,43,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_6_43 (NetStamp.Single.combine eirect_6_43 firect_6_43)) (NetStamp.Single.combine (NetStamp.Single.combine girect_6_43 qirect_6_43) (NetStamp.Single.combine rirect_6_43 sirect_6_43))) (by decide +kernel)
theorem final_6_100 : Done [6,100,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_6_100 eirect_6_100) (NetStamp.Single.combine firect_6_100 girect_6_100)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_6_100 iirect_6_100) (NetStamp.Single.combine qirect_6_100 rirect_6_100))) (by decide +kernel)
theorem row6 : RowOk 6 targets6 :=
  (attach defghiquDone_6_7 (attach defghiquDone_6_8 (attach final_6_10 (attach defghiquDone_6_12 (attach defghiquDone_6_13 (attach defghiquDone_6_18 (attach final_6_20 (attach defghiquDone_6_26 (attach defghiquDone_6_27 (attach defghiquDone_6_28 (attach defghiquDone_6_30 (attach final_6_31 (attach defghiquDone_6_32 (attach defghiquDone_6_34 (attach defghiquDone_6_35 (attach defghiquDone_6_36 (attach defghiquDone_6_37 (attach defghiquDone_6_38 (attach defghiquDone_6_39 (attach defghiquDone_6_40 (attach defghiquDone_6_41 (attach defghiquDone_6_42 (attach final_6_43 (attach defghiquDone_6_44 (attach defghiquDone_6_46 (attach defghiquDone_6_47 (attach defghiquDone_6_48 (attach defghiquDone_6_50 (attach defghiquDone_6_51 (attach defghiquDone_6_52 (attach defghiquDone_6_53 (attach defghiquDone_6_55 (attach defghiquDone_6_56 (attach defghiquDone_6_57 (attach defghiquDone_6_58 (attach defghiquDone_6_60 (attach defghiquDone_6_63 (attach defghiquDone_6_65 (attach defghiquDone_6_68 (attach final_6_100 (attach defghiquDone_6_102 (attach defghiquDone_6_106 (attach defghiquDone_6_107 (attach defghiquDone_6_108 (attach defghiquDone_6_112 (attach defghiquDone_6_113 (attach defghiquDone_6_118 (attach defghiquDone_6_120 rowNil))))))))))))))))))))))))))))))))))))))))))))))))

theorem final_7_10 : Done [7,10,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_7_10 (NetStamp.Single.combine eirect_7_10 firect_7_10)) (NetStamp.Single.combine girect_7_10 (NetStamp.Single.combine iirect_7_10 rirect_7_10))) (by decide +kernel)
theorem final_7_20 : Done [7,20,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_7_20 eirect_7_20) (NetStamp.Single.combine firect_7_20 girect_7_20)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_7_20 iirect_7_20) (NetStamp.Single.combine qirect_7_20 rirect_7_20))) (by decide +kernel)
theorem final_7_32 : Done [7,32,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_7_32 (NetStamp.Single.combine eirect_7_32 firect_7_32)) (NetStamp.Single.combine girect_7_32 (NetStamp.Single.combine iirect_7_32 rirect_7_32))) (by decide +kernel)
theorem final_7_76 : Done [7,76,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_7_76 (NetStamp.Single.combine eirect_7_76 firect_7_76)) (NetStamp.Single.combine girect_7_76 (NetStamp.Single.combine hirect_7_76 rirect_7_76))) (by decide +kernel)
theorem final_7_81 : Done [7,81,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_7_81 (NetStamp.Single.combine eirect_7_81 firect_7_81)) (NetStamp.Single.combine girect_7_81 (NetStamp.Single.combine hirect_7_81 rirect_7_81))) (by decide +kernel)
theorem final_7_100 : Done [7,100,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_7_100 (NetStamp.Single.combine eirect_7_100 firect_7_100)) (NetStamp.Single.combine girect_7_100 (NetStamp.Single.combine iirect_7_100 rirect_7_100))) (by decide +kernel)
theorem final_7_114 : Done [7,114,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_7_114 eirect_7_114) (NetStamp.Single.combine firect_7_114 girect_7_114)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_7_114 iirect_7_114) (NetStamp.Single.combine qirect_7_114 rirect_7_114))) (by decide +kernel)
theorem final_7_124 : Done [7,124,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_7_124 eirect_7_124) (NetStamp.Single.combine firect_7_124 girect_7_124)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_7_124 iirect_7_124) (NetStamp.Single.combine qirect_7_124 rirect_7_124))) (by decide +kernel)
theorem row7 : RowOk 7 targets7 :=
  (attach defghiquDone_7_8 (attach final_7_10 (attach defghiquDone_7_11 (attach defghiquDone_7_12 (attach defghiquDone_7_13 (attach defghiquDone_7_16 (attach defghiquDone_7_17 (attach final_7_20 (attach defghiquDone_7_22 (attach defghiquDone_7_28 (attach defghiquDone_7_31 (attach final_7_32 (attach defghiquDone_7_36 (attach defghiquDone_7_38 (attach defghiquDone_7_39 (attach defghiquDone_7_41 (attach defghiquDone_7_43 (attach defghiquDone_7_46 (attach defghiquDone_7_47 (attach defghiquDone_7_51 (attach defghiquDone_7_52 (attach defghiquDone_7_55 (attach defghiquDone_7_56 (attach defghiquDone_7_57 (attach defghiquDone_7_58 (attach defghiquDone_7_59 (attach defghiquDone_7_61 (attach defghiquDone_7_63 (attach defghiquDone_7_64 (attach defghiquDone_7_65 (attach defghiquDone_7_66 (attach defghiquDone_7_67 (attach defghiquDone_7_68 (attach defghiquDone_7_69 (attach defghiquDone_7_71 (attach defghiquDone_7_72 (attach defghiquDone_7_73 (attach defghiquDone_7_74 (attach final_7_76 (attach defghiquDone_7_80 (attach final_7_81 (attach defghiquDone_7_83 (attach defghiquDone_7_86 (attach defghiquDone_7_87 (attach defghiquDone_7_88 (attach defghiquDone_7_92 (attach defghiquDone_7_93 (attach defghiquDone_7_94 (attach defghiquDone_7_96 (attach defghiquDone_7_97 (attach defghiquDone_7_98 (attach final_7_100 (attach defghiquDone_7_102 (attach defghiquDone_7_106 (attach defghiquDone_7_107 (attach defghiquDone_7_108 (attach defghiquDone_7_111 (attach defghiquDone_7_112 (attach defghiquDone_7_113 (attach final_7_114 (attach defghiquDone_7_116 (attach defghiquDone_7_117 (attach defghiquDone_7_118 (attach defghiquDone_7_120 (attach final_7_124 rowNil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem row8 : RowOk 8 targets8 :=
  (attach defghiquDone_8_10 (attach defghiquDone_8_28 (attach defghiquDone_8_30 (attach defghiquDone_8_31 (attach defghiquDone_8_32 (attach defghiquDone_8_35 (attach defghiquDone_8_36 (attach defghiquDone_8_37 (attach defghiquDone_8_40 (attach defghiquDone_8_50 (attach defghiquDone_8_52 (attach defghiquDone_8_57 (attach defghiquDone_8_58 (attach defghiquDone_8_60 (attach defghiquDone_8_61 (attach defghiquDone_8_65 (attach defghiquDone_8_66 (attach defghiquDone_8_76 (attach defghiquDone_8_80 (attach defghiquDone_8_81 (attach defghiquDone_8_82 (attach defghiquDone_8_86 (attach defghiquDone_8_90 (attach defghiquDone_8_100 (attach defghiquDone_8_106 (attach defghiquDone_8_112 (attach defghiquDone_8_120 rowNil)))))))))))))))))))))))))))

theorem row9 : RowOk 9 targets9 :=
  rowNil

theorem final_10_20 : Done [10,20,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_10_20 eirect_10_20) (NetStamp.Single.combine firect_10_20 girect_10_20)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_10_20 iirect_10_20) (NetStamp.Single.combine rirect_10_20 sirect_10_20))) (by decide +kernel)
theorem final_10_22 : Done [10,22,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_10_22 firect_10_22) (NetStamp.Single.combine girect_10_22 hirect_10_22)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_10_22 qirect_10_22) (NetStamp.Single.combine rirect_10_22 sirect_10_22))) (by decide +kernel)
theorem final_10_32 : Done [10,32,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_10_32 eirect_10_32) (NetStamp.Single.combine firect_10_32 girect_10_32)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_10_32 iirect_10_32) (NetStamp.Single.combine qirect_10_32 rirect_10_32))) (by decide +kernel)
theorem final_10_36 : Done [10,36,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_10_36 (NetStamp.Single.combine firect_10_36 girect_10_36)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_10_36 iirect_10_36) (NetStamp.Single.combine sirect_10_36 virect_10_36))) (by decide +kernel)
theorem final_10_38 : Done [10,38,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_10_38 (NetStamp.Single.combine eirect_10_38 firect_10_38)) (NetStamp.Single.combine girect_10_38 (NetStamp.Single.combine hirect_10_38 sirect_10_38))) (by decide +kernel)
theorem final_10_41 : Done [10,41,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_10_41 firect_10_41) (NetStamp.Single.combine girect_10_41 hirect_10_41)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_10_41 qirect_10_41) (NetStamp.Single.combine rirect_10_41 sirect_10_41))) (by decide +kernel)
theorem final_10_43 : Done [10,43,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_10_43 eirect_10_43) (NetStamp.Single.combine firect_10_43 girect_10_43)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_10_43 iirect_10_43) (NetStamp.Single.combine qirect_10_43 (NetStamp.Single.combine rirect_10_43 sirect_10_43)))) (by decide +kernel)
theorem final_10_61 : Done [10,61,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_10_61 eirect_10_61) (NetStamp.Single.combine firect_10_61 girect_10_61)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_10_61 iirect_10_61) (NetStamp.Single.combine rirect_10_61 sirect_10_61))) (by decide +kernel)
theorem final_10_66 : Done [10,66,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_10_66 eirect_10_66) (NetStamp.Single.combine firect_10_66 girect_10_66)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_10_66 iirect_10_66) (NetStamp.Single.combine qirect_10_66 rirect_10_66))) (by decide +kernel)
theorem final_10_67 : Done [10,67,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_10_67 firect_10_67) (NetStamp.Single.combine girect_10_67 hirect_10_67)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_10_67 qirect_10_67) (NetStamp.Single.combine rirect_10_67 sirect_10_67))) (by decide +kernel)
theorem final_10_71 : Done [10,71,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_10_71 eirect_10_71) (NetStamp.Single.combine firect_10_71 girect_10_71)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_10_71 iirect_10_71) (NetStamp.Single.combine qirect_10_71 rirect_10_71))) (by decide +kernel)
theorem final_10_74 : Done [10,74,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_10_74 eirect_10_74) (NetStamp.Single.combine firect_10_74 girect_10_74)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_10_74 iirect_10_74) (NetStamp.Single.combine qirect_10_74 rirect_10_74))) (by decide +kernel)
theorem final_10_81 : Done [10,81,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_10_81 (NetStamp.Single.combine firect_10_81 girect_10_81)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_10_81 iirect_10_81) (NetStamp.Single.combine qirect_10_81 rirect_10_81))) (by decide +kernel)
theorem final_10_83 : Done [10,83,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_10_83 eirect_10_83) (NetStamp.Single.combine firect_10_83 girect_10_83)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_10_83 iirect_10_83) (NetStamp.Single.combine qirect_10_83 rirect_10_83))) (by decide +kernel)
theorem final_10_88 : Done [10,88,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_10_88 eirect_10_88) (NetStamp.Single.combine firect_10_88 girect_10_88)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_10_88 iirect_10_88) (NetStamp.Single.combine sirect_10_88 virect_10_88))) (by decide +kernel)
theorem final_10_92 : Done [10,92,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_10_92 eirect_10_92) (NetStamp.Single.combine firect_10_92 girect_10_92)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_10_92 iirect_10_92) (NetStamp.Single.combine qirect_10_92 rirect_10_92))) (by decide +kernel)
theorem final_10_93 : Done [10,93,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_10_93 eirect_10_93) (NetStamp.Single.combine firect_10_93 girect_10_93)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_10_93 iirect_10_93) (NetStamp.Single.combine qirect_10_93 (NetStamp.Single.combine rirect_10_93 sirect_10_93)))) (by decide +kernel)
theorem final_10_96 : Done [10,96,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_10_96 eirect_10_96) (NetStamp.Single.combine firect_10_96 girect_10_96)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_10_96 iirect_10_96) (NetStamp.Single.combine qirect_10_96 rirect_10_96))) (by decide +kernel)
theorem final_10_100 : Done [10,100,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_10_100 (NetStamp.Single.combine eirect_10_100 firect_10_100)) (NetStamp.Single.combine (NetStamp.Single.combine girect_10_100 hirect_10_100) (NetStamp.Single.combine iirect_10_100 sirect_10_100))) (by decide +kernel)
theorem final_10_114 : Done [10,114,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_10_114 eirect_10_114) (NetStamp.Single.combine firect_10_114 girect_10_114)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_10_114 iirect_10_114) (NetStamp.Single.combine sirect_10_114 virect_10_114))) (by decide +kernel)
theorem final_10_116 : Done [10,116,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_10_116 eirect_10_116) (NetStamp.Single.combine firect_10_116 girect_10_116)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_10_116 iirect_10_116) (NetStamp.Single.combine qirect_10_116 rirect_10_116))) (by decide +kernel)
theorem final_10_124 : Done [10,124,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_10_124 (NetStamp.Single.combine firect_10_124 girect_10_124)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_10_124 iirect_10_124) (NetStamp.Single.combine rirect_10_124 sirect_10_124))) (by decide +kernel)
theorem row10 : RowOk 10 targets10 :=
  (attach defghiquDone_10_12 (attach final_10_20 (attach final_10_22 (attach defghiquDone_10_31 (attach final_10_32 (attach final_10_36 (attach final_10_38 (attach final_10_41 (attach final_10_43 (attach defghiquDone_10_46 (attach defghiquDone_10_48 (attach defghiquDone_10_52 (attach defghiquDone_10_56 (attach defghiquDone_10_57 (attach defghiquDone_10_58 (attach final_10_61 (attach defghiquDone_10_63 (attach final_10_66 (attach final_10_67 (attach defghiquDone_10_68 (attach final_10_71 (attach defghiquDone_10_72 (attach defghiquDone_10_73 (attach final_10_74 (attach final_10_81 (attach final_10_83 (attach defghiquDone_10_86 (attach final_10_88 (attach final_10_92 (attach final_10_93 (attach final_10_96 (attach defghiquDone_10_98 (attach final_10_100 (attach defghiquDone_10_106 (attach defghiquDone_10_108 (attach defghiquDone_10_111 (attach defghiquDone_10_112 (attach defghiquDone_10_113 (attach final_10_114 (attach final_10_116 (attach defghiquDone_10_118 (attach defghiquDone_10_120 (attach final_10_124 rowNil)))))))))))))))))))))))))))))))))))))))))))

theorem row11 : RowOk 11 targets11 :=
  rowNil

theorem final_12_31 : Done [12,31,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_12_31 eirect_12_31) (NetStamp.Single.combine firect_12_31 girect_12_31)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_12_31 iirect_12_31) (NetStamp.Single.combine qirect_12_31 rirect_12_31))) (by decide +kernel)
theorem final_12_37 : Done [12,37,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_12_37 eirect_12_37) (NetStamp.Single.combine firect_12_37 girect_12_37)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_12_37 iirect_12_37) (NetStamp.Single.combine sirect_12_37 virect_12_37))) (by decide +kernel)
theorem final_12_65 : Done [12,65,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_12_65 (NetStamp.Single.combine eirect_12_65 firect_12_65)) (NetStamp.Single.combine (NetStamp.Single.combine girect_12_65 hirect_12_65) (NetStamp.Single.combine iirect_12_65 rirect_12_65))) (by decide +kernel)
theorem final_12_87 : Done [12,87,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_12_87 eirect_12_87) (NetStamp.Single.combine firect_12_87 girect_12_87)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_12_87 iirect_12_87) (NetStamp.Single.combine sirect_12_87 virect_12_87))) (by decide +kernel)
theorem final_12_112 : Done [12,112,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_12_112 eirect_12_112) (NetStamp.Single.combine firect_12_112 girect_12_112)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_12_112 iirect_12_112) (NetStamp.Single.combine sirect_12_112 virect_12_112))) (by decide +kernel)
theorem row12 : RowOk 12 targets12 :=
  (attach final_12_31 (attach defghiquDone_12_32 (attach defghiquDone_12_35 (attach defghiquDone_12_36 (attach final_12_37 (attach defghiquDone_12_40 (attach defghiquDone_12_52 (attach defghiquDone_12_55 (attach defghiquDone_12_57 (attach defghiquDone_12_58 (attach defghiquDone_12_60 (attach final_12_65 (attach defghiquDone_12_66 (attach defghiquDone_12_67 (attach defghiquDone_12_80 (attach defghiquDone_12_85 (attach final_12_87 (attach defghiquDone_12_88 (attach defghiquDone_12_92 (attach defghiquDone_12_93 (attach defghiquDone_12_100 (attach final_12_112 (attach defghiquDone_12_120 rowNil)))))))))))))))))))))))

theorem row13 : RowOk 13 targets13 :=
  rowNil

theorem row14 : RowOk 14 targets14 :=
  rowNil

theorem final_15_6 : Done [15,6,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_15_6 (NetStamp.Single.combine eirect_15_6 girect_15_6)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_6 iirect_15_6) (NetStamp.Single.combine qirect_15_6 rirect_15_6))) (by decide +kernel)
theorem final_15_7 : Done [15,7,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_7 eirect_15_7) (NetStamp.Single.combine firect_15_7 girect_15_7)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_7 iirect_15_7) (NetStamp.Single.combine qirect_15_7 rirect_15_7))) (by decide +kernel)
theorem final_15_10 : Done [15,10,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_10 firect_15_10) (NetStamp.Single.combine girect_15_10 hirect_15_10)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_10 qirect_15_10) (NetStamp.Single.combine rirect_15_10 sirect_15_10))) (by decide +kernel)
theorem final_15_11 : Done [15,11,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_11 firect_15_11) (NetStamp.Single.combine girect_15_11 hirect_15_11)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_11 qirect_15_11) (NetStamp.Single.combine rirect_15_11 sirect_15_11))) (by decide +kernel)
theorem final_15_12 : Done [15,12,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_12 (NetStamp.Single.combine firect_15_12 girect_15_12)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_12 iirect_15_12) (NetStamp.Single.combine qirect_15_12 rirect_15_12))) (by decide +kernel)
theorem final_15_13 : Done [15,13,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_13 (NetStamp.Single.combine firect_15_13 girect_15_13)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_13 iirect_15_13) (NetStamp.Single.combine qirect_15_13 rirect_15_13))) (by decide +kernel)
theorem final_15_16 : Done [15,16,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_16 firect_15_16) (NetStamp.Single.combine girect_15_16 hirect_15_16)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_16 qirect_15_16) (NetStamp.Single.combine rirect_15_16 sirect_15_16))) (by decide +kernel)
theorem final_15_17 : Done [15,17,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_17 eirect_15_17) (NetStamp.Single.combine firect_15_17 girect_15_17)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_17 iirect_15_17) (NetStamp.Single.combine qirect_15_17 (NetStamp.Single.combine rirect_15_17 sirect_15_17)))) (by decide +kernel)
theorem final_15_18 : Done [15,18,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_18 firect_15_18) (NetStamp.Single.combine girect_15_18 hirect_15_18)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_18 qirect_15_18) (NetStamp.Single.combine rirect_15_18 sirect_15_18))) (by decide +kernel)
theorem final_15_20 : Done [15,20,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_20 firect_15_20) (NetStamp.Single.combine girect_15_20 hirect_15_20)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_20 qirect_15_20) (NetStamp.Single.combine rirect_15_20 (NetStamp.Single.combine sirect_15_20 uirect_15_20)))) (by decide +kernel)
theorem final_15_21 : Done [15,21,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_21 (NetStamp.Single.combine iirect_15_21 qirect_15_21)) (NetStamp.Single.combine rirect_15_21 (NetStamp.Single.combine sirect_15_21 uirect_15_21))) (by decide +kernel)
theorem final_15_22 : Done [15,22,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_22 eirect_15_22) (NetStamp.Single.combine firect_15_22 girect_15_22)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_22 iirect_15_22) (NetStamp.Single.combine qirect_15_22 (NetStamp.Single.combine rirect_15_22 sirect_15_22)))) (by decide +kernel)
theorem final_15_31 : Done [15,31,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_31 firect_15_31) (NetStamp.Single.combine girect_15_31 hirect_15_31)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_31 qirect_15_31) (NetStamp.Single.combine rirect_15_31 sirect_15_31))) (by decide +kernel)
theorem final_15_32 : Done [15,32,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_32 eirect_15_32) (NetStamp.Single.combine firect_15_32 girect_15_32)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_32 iirect_15_32) (NetStamp.Single.combine qirect_15_32 rirect_15_32))) (by decide +kernel)
theorem final_15_36 : Done [15,36,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_36 eirect_15_36) (NetStamp.Single.combine firect_15_36 girect_15_36)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_36 iirect_15_36) (NetStamp.Single.combine qirect_15_36 rirect_15_36))) (by decide +kernel)
theorem final_15_38 : Done [15,38,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_38 (NetStamp.Single.combine firect_15_38 girect_15_38)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_38 iirect_15_38) (NetStamp.Single.combine qirect_15_38 sirect_15_38))) (by decide +kernel)
theorem final_15_39 : Done [15,39,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_39 eirect_15_39) (NetStamp.Single.combine firect_15_39 girect_15_39)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_39 iirect_15_39) (NetStamp.Single.combine qirect_15_39 rirect_15_39))) (by decide +kernel)
theorem final_15_41 : Done [15,41,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_41 firect_15_41) (NetStamp.Single.combine girect_15_41 hirect_15_41)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_41 qirect_15_41) (NetStamp.Single.combine rirect_15_41 (NetStamp.Single.combine sirect_15_41 uirect_15_41)))) (by decide +kernel)
theorem final_15_43 : Done [15,43,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_43 firect_15_43) (NetStamp.Single.combine girect_15_43 hirect_15_43)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_43 qirect_15_43) (NetStamp.Single.combine rirect_15_43 sirect_15_43))) (by decide +kernel)
theorem final_15_44 : Done [15,44,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_44 eirect_15_44) (NetStamp.Single.combine firect_15_44 girect_15_44)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_44 iirect_15_44) (NetStamp.Single.combine qirect_15_44 (NetStamp.Single.combine rirect_15_44 uirect_15_44)))) (by decide +kernel)
theorem final_15_46 : Done [15,46,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_46 (NetStamp.Single.combine firect_15_46 girect_15_46)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_46 iirect_15_46) (NetStamp.Single.combine qirect_15_46 rirect_15_46))) (by decide +kernel)
theorem final_15_49 : Done [15,49,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_49 (NetStamp.Single.combine firect_15_49 girect_15_49)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_49 iirect_15_49) (NetStamp.Single.combine qirect_15_49 rirect_15_49))) (by decide +kernel)
theorem final_15_50 : Done [15,50,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_50 firect_15_50) (NetStamp.Single.combine girect_15_50 hirect_15_50)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_50 qirect_15_50) (NetStamp.Single.combine rirect_15_50 sirect_15_50))) (by decide +kernel)
theorem final_15_51 : Done [15,51,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_51 eirect_15_51) (NetStamp.Single.combine firect_15_51 girect_15_51)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_51 iirect_15_51) (NetStamp.Single.combine qirect_15_51 rirect_15_51))) (by decide +kernel)
theorem final_15_52 : Done [15,52,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_52 eirect_15_52) (NetStamp.Single.combine firect_15_52 girect_15_52)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_52 iirect_15_52) (NetStamp.Single.combine qirect_15_52 rirect_15_52))) (by decide +kernel)
theorem final_15_53 : Done [15,53,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_53 (NetStamp.Single.combine firect_15_53 girect_15_53)) (NetStamp.Single.combine hirect_15_53 (NetStamp.Single.combine qirect_15_53 rirect_15_53))) (by decide +kernel)
theorem final_15_56 : Done [15,56,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_56 eirect_15_56) (NetStamp.Single.combine firect_15_56 girect_15_56)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_56 iirect_15_56) (NetStamp.Single.combine qirect_15_56 rirect_15_56))) (by decide +kernel)
theorem final_15_57 : Done [15,57,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_57 eirect_15_57) (NetStamp.Single.combine firect_15_57 girect_15_57)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_57 iirect_15_57) (NetStamp.Single.combine qirect_15_57 rirect_15_57))) (by decide +kernel)
theorem final_15_58 : Done [15,58,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_15_58 (NetStamp.Single.combine eirect_15_58 firect_15_58)) (NetStamp.Single.combine (NetStamp.Single.combine girect_15_58 hirect_15_58) (NetStamp.Single.combine iirect_15_58 rirect_15_58))) (by decide +kernel)
theorem final_15_59 : Done [15,59,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_59 eirect_15_59) (NetStamp.Single.combine firect_15_59 girect_15_59)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_59 iirect_15_59) (NetStamp.Single.combine qirect_15_59 rirect_15_59))) (by decide +kernel)
theorem final_15_61 : Done [15,61,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_61 firect_15_61) (NetStamp.Single.combine girect_15_61 hirect_15_61)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_61 qirect_15_61) (NetStamp.Single.combine rirect_15_61 (NetStamp.Single.combine sirect_15_61 uirect_15_61)))) (by decide +kernel)
theorem final_15_63 : Done [15,63,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_63 eirect_15_63) (NetStamp.Single.combine firect_15_63 girect_15_63)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_63 iirect_15_63) (NetStamp.Single.combine qirect_15_63 (NetStamp.Single.combine rirect_15_63 sirect_15_63)))) (by decide +kernel)
theorem final_15_66 : Done [15,66,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_66 eirect_15_66) (NetStamp.Single.combine firect_15_66 girect_15_66)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_66 iirect_15_66) (NetStamp.Single.combine qirect_15_66 (NetStamp.Single.combine rirect_15_66 sirect_15_66)))) (by decide +kernel)
theorem final_15_67 : Done [15,67,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_67 eirect_15_67) (NetStamp.Single.combine firect_15_67 girect_15_67)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_67 iirect_15_67) (NetStamp.Single.combine qirect_15_67 (NetStamp.Single.combine rirect_15_67 sirect_15_67)))) (by decide +kernel)
theorem final_15_68 : Done [15,68,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_68 eirect_15_68) (NetStamp.Single.combine firect_15_68 girect_15_68)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_68 iirect_15_68) (NetStamp.Single.combine qirect_15_68 (NetStamp.Single.combine rirect_15_68 sirect_15_68)))) (by decide +kernel)
theorem final_15_69 : Done [15,69,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_69 eirect_15_69) (NetStamp.Single.combine firect_15_69 girect_15_69)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_69 iirect_15_69) (NetStamp.Single.combine qirect_15_69 (NetStamp.Single.combine rirect_15_69 sirect_15_69)))) (by decide +kernel)
theorem final_15_71 : Done [15,71,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_71 firect_15_71) (NetStamp.Single.combine girect_15_71 hirect_15_71)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_71 qirect_15_71) (NetStamp.Single.combine rirect_15_71 sirect_15_71))) (by decide +kernel)
theorem final_15_72 : Done [15,72,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_72 eirect_15_72) (NetStamp.Single.combine firect_15_72 girect_15_72)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_72 iirect_15_72) (NetStamp.Single.combine qirect_15_72 rirect_15_72))) (by decide +kernel)
theorem final_15_73 : Done [15,73,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_73 (NetStamp.Single.combine firect_15_73 girect_15_73)) (NetStamp.Single.combine hirect_15_73 (NetStamp.Single.combine iirect_15_73 rirect_15_73))) (by decide +kernel)
theorem final_15_74 : Done [15,74,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine firect_15_74 (NetStamp.Single.combine girect_15_74 hirect_15_74)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_74 qirect_15_74) (NetStamp.Single.combine rirect_15_74 sirect_15_74))) (by decide +kernel)
theorem final_15_76 : Done [15,76,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_76 (NetStamp.Single.combine firect_15_76 girect_15_76)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_76 iirect_15_76) (NetStamp.Single.combine rirect_15_76 sirect_15_76))) (by decide +kernel)
theorem final_15_81 : Done [15,81,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_81 firect_15_81) (NetStamp.Single.combine girect_15_81 hirect_15_81)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_81 qirect_15_81) (NetStamp.Single.combine rirect_15_81 (NetStamp.Single.combine sirect_15_81 uirect_15_81)))) (by decide +kernel)
theorem final_15_83 : Done [15,83,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_83 firect_15_83) (NetStamp.Single.combine girect_15_83 hirect_15_83)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_83 qirect_15_83) (NetStamp.Single.combine rirect_15_83 sirect_15_83))) (by decide +kernel)
theorem final_15_84 : Done [15,84,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_84 (NetStamp.Single.combine firect_15_84 girect_15_84)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_84 iirect_15_84) (NetStamp.Single.combine qirect_15_84 rirect_15_84))) (by decide +kernel)
theorem final_15_86 : Done [15,86,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_86 firect_15_86) (NetStamp.Single.combine girect_15_86 hirect_15_86)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_86 qirect_15_86) (NetStamp.Single.combine rirect_15_86 sirect_15_86))) (by decide +kernel)
theorem final_15_88 : Done [15,88,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_88 eirect_15_88) (NetStamp.Single.combine firect_15_88 girect_15_88)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_88 iirect_15_88) (NetStamp.Single.combine qirect_15_88 rirect_15_88))) (by decide +kernel)
theorem final_15_89 : Done [15,89,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_89 firect_15_89) (NetStamp.Single.combine girect_15_89 hirect_15_89)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_89 qirect_15_89) (NetStamp.Single.combine rirect_15_89 sirect_15_89))) (by decide +kernel)
theorem final_15_93 : Done [15,93,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine firect_15_93 girect_15_93) (NetStamp.Single.combine hirect_15_93 iirect_15_93)) (NetStamp.Single.combine (NetStamp.Single.combine qirect_15_93 rirect_15_93) (NetStamp.Single.combine sirect_15_93 uirect_15_93))) (by decide +kernel)
theorem final_15_95 : Done [15,95,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine girect_15_95 (NetStamp.Single.combine iirect_15_95 qirect_15_95)) (NetStamp.Single.combine rirect_15_95 (NetStamp.Single.combine sirect_15_95 uirect_15_95))) (by decide +kernel)
theorem final_15_96 : Done [15,96,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_96 firect_15_96) (NetStamp.Single.combine girect_15_96 hirect_15_96)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_96 qirect_15_96) (NetStamp.Single.combine rirect_15_96 sirect_15_96))) (by decide +kernel)
theorem final_15_98 : Done [15,98,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_98 (NetStamp.Single.combine firect_15_98 girect_15_98)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_98 iirect_15_98) (NetStamp.Single.combine qirect_15_98 rirect_15_98))) (by decide +kernel)
theorem final_15_99 : Done [15,99,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine girect_15_99 (NetStamp.Single.combine hirect_15_99 iirect_15_99)) (NetStamp.Single.combine (NetStamp.Single.combine qirect_15_99 rirect_15_99) (NetStamp.Single.combine sirect_15_99 uirect_15_99))) (by decide +kernel)
theorem final_15_100 : Done [15,100,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine firect_15_100 girect_15_100) (NetStamp.Single.combine hirect_15_100 iirect_15_100)) (NetStamp.Single.combine (NetStamp.Single.combine qirect_15_100 rirect_15_100) (NetStamp.Single.combine sirect_15_100 uirect_15_100))) (by decide +kernel)
theorem final_15_102 : Done [15,102,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_102 firect_15_102) (NetStamp.Single.combine girect_15_102 hirect_15_102)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_102 qirect_15_102) (NetStamp.Single.combine rirect_15_102 sirect_15_102))) (by decide +kernel)
theorem final_15_106 : Done [15,106,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_106 firect_15_106) (NetStamp.Single.combine girect_15_106 hirect_15_106)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_106 qirect_15_106) (NetStamp.Single.combine rirect_15_106 sirect_15_106))) (by decide +kernel)
theorem final_15_111 : Done [15,111,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_111 eirect_15_111) (NetStamp.Single.combine firect_15_111 girect_15_111)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_111 iirect_15_111) (NetStamp.Single.combine qirect_15_111 rirect_15_111))) (by decide +kernel)
theorem final_15_112 : Done [15,112,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_112 (NetStamp.Single.combine firect_15_112 girect_15_112)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_112 iirect_15_112) (NetStamp.Single.combine qirect_15_112 rirect_15_112))) (by decide +kernel)
theorem final_15_113 : Done [15,113,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_113 (NetStamp.Single.combine firect_15_113 girect_15_113)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_113 iirect_15_113) (NetStamp.Single.combine qirect_15_113 rirect_15_113))) (by decide +kernel)
theorem final_15_114 : Done [15,114,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_114 firect_15_114) (NetStamp.Single.combine girect_15_114 hirect_15_114)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_114 qirect_15_114) (NetStamp.Single.combine rirect_15_114 sirect_15_114))) (by decide +kernel)
theorem final_15_116 : Done [15,116,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_15_116 eirect_15_116) (NetStamp.Single.combine firect_15_116 (NetStamp.Single.combine girect_15_116 hirect_15_116))) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_116 qirect_15_116) (NetStamp.Single.combine rirect_15_116 (NetStamp.Single.combine sirect_15_116 uirect_15_116)))) (by decide +kernel)
theorem final_15_118 : Done [15,118,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_118 (NetStamp.Single.combine firect_15_118 girect_15_118)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_118 iirect_15_118) (NetStamp.Single.combine qirect_15_118 rirect_15_118))) (by decide +kernel)
theorem final_15_119 : Done [15,119,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine hirect_15_119 qirect_15_119) (NetStamp.Single.combine rirect_15_119 (NetStamp.Single.combine sirect_15_119 uirect_15_119))) (by decide +kernel)
theorem final_15_124 : Done [15,124,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_15_124 firect_15_124) (NetStamp.Single.combine girect_15_124 hirect_15_124)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_15_124 qirect_15_124) (NetStamp.Single.combine rirect_15_124 (NetStamp.Single.combine sirect_15_124 uirect_15_124)))) (by decide +kernel)
theorem row15 : RowOk 15 targets15 :=
  (attach final_15_6 (attach final_15_7 (attach defghiquDone_15_8 (attach final_15_10 (attach final_15_11 (attach final_15_12 (attach final_15_13 (attach final_15_16 (attach final_15_17 (attach final_15_18 (attach final_15_20 (attach final_15_21 (attach final_15_22 (attach defghiquDone_15_26 (attach defghiquDone_15_28 (attach final_15_31 (attach final_15_32 (attach final_15_36 (attach final_15_38 (attach final_15_39 (attach final_15_41 (attach final_15_43 (attach final_15_44 (attach final_15_46 (attach defghiquDone_15_48 (attach final_15_49 (attach final_15_50 (attach final_15_51 (attach final_15_52 (attach final_15_53 (attach final_15_56 (attach final_15_57 (attach final_15_58 (attach final_15_59 (attach final_15_61 (attach final_15_63 (attach final_15_66 (attach final_15_67 (attach final_15_68 (attach final_15_69 (attach final_15_71 (attach final_15_72 (attach final_15_73 (attach final_15_74 (attach final_15_76 (attach defghiquDone_15_78 (attach final_15_81 (attach final_15_83 (attach final_15_84 (attach final_15_86 (attach final_15_88 (attach final_15_89 (attach final_15_93 (attach final_15_95 (attach final_15_96 (attach final_15_98 (attach final_15_99 (attach final_15_100 (attach final_15_102 (attach final_15_106 (attach defghiquDone_15_108 (attach final_15_111 (attach final_15_112 (attach final_15_113 (attach final_15_114 (attach final_15_116 (attach final_15_118 (attach final_15_119 (attach defghiquDone_15_120 (attach final_15_124 rowNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem final_16_10 : Done [16,10,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_16_10 eirect_16_10) (NetStamp.Single.combine firect_16_10 girect_16_10)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_16_10 iirect_16_10) (NetStamp.Single.combine qirect_16_10 (NetStamp.Single.combine rirect_16_10 sirect_16_10)))) (by decide +kernel)
theorem final_16_40 : Done [16,40,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_16_40 eirect_16_40) (NetStamp.Single.combine firect_16_40 girect_16_40)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_16_40 iirect_16_40) (NetStamp.Single.combine qirect_16_40 sirect_16_40))) (by decide +kernel)
theorem final_16_43 : Done [16,43,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_16_43 eirect_16_43) (NetStamp.Single.combine firect_16_43 girect_16_43)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_16_43 iirect_16_43) (NetStamp.Single.combine qirect_16_43 rirect_16_43))) (by decide +kernel)
theorem final_16_66 : Done [16,66,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_16_66 eirect_16_66) (NetStamp.Single.combine firect_16_66 girect_16_66)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_16_66 iirect_16_66) (NetStamp.Single.combine sirect_16_66 virect_16_66))) (by decide +kernel)
theorem final_16_67 : Done [16,67,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_16_67 eirect_16_67) (NetStamp.Single.combine firect_16_67 girect_16_67)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_16_67 iirect_16_67) (NetStamp.Single.combine qirect_16_67 (NetStamp.Single.combine rirect_16_67 sirect_16_67)))) (by decide +kernel)
theorem final_16_90 : Done [16,90,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_16_90 eirect_16_90) (NetStamp.Single.combine firect_16_90 girect_16_90)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_16_90 iirect_16_90) (NetStamp.Single.combine qirect_16_90 rirect_16_90))) (by decide +kernel)
theorem final_16_92 : Done [16,92,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_16_92 (NetStamp.Single.combine eirect_16_92 firect_16_92)) (NetStamp.Single.combine girect_16_92 (NetStamp.Single.combine qirect_16_92 rirect_16_92))) (by decide +kernel)
theorem final_16_93 : Done [16,93,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_16_93 (NetStamp.Single.combine eirect_16_93 firect_16_93)) (NetStamp.Single.combine (NetStamp.Single.combine girect_16_93 iirect_16_93) (NetStamp.Single.combine qirect_16_93 rirect_16_93))) (by decide +kernel)
theorem final_16_100 : Done [16,100,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_16_100 (NetStamp.Single.combine firect_16_100 girect_16_100)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_16_100 iirect_16_100) (NetStamp.Single.combine rirect_16_100 sirect_16_100))) (by decide +kernel)
theorem row16 : RowOk 16 targets16 :=
  (attach final_16_10 (attach defghiquDone_16_30 (attach defghiquDone_16_38 (attach final_16_40 (attach defghiquDone_16_42 (attach final_16_43 (attach defghiquDone_16_50 (attach defghiquDone_16_52 (attach defghiquDone_16_55 (attach defghiquDone_16_58 (attach defghiquDone_16_60 (attach defghiquDone_16_63 (attach final_16_66 (attach final_16_67 (attach defghiquDone_16_76 (attach defghiquDone_16_80 (attach defghiquDone_16_85 (attach defghiquDone_16_87 (attach defghiquDone_16_88 (attach final_16_90 (attach final_16_92 (attach final_16_93 (attach final_16_100 (attach defghiquDone_16_112 (attach defghiquDone_16_118 (attach defghiquDone_16_120 rowNil))))))))))))))))))))))))))

theorem final_17_10 : Done [17,10,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_17_10 (NetStamp.Single.combine eirect_17_10 firect_17_10)) (NetStamp.Single.combine (NetStamp.Single.combine girect_17_10 iirect_17_10) (NetStamp.Single.combine qirect_17_10 rirect_17_10))) (by decide +kernel)
theorem final_17_16 : Done [17,16,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_17_16 eirect_17_16) (NetStamp.Single.combine firect_17_16 girect_17_16)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_17_16 iirect_17_16) (NetStamp.Single.combine qirect_17_16 (NetStamp.Single.combine rirect_17_16 sirect_17_16)))) (by decide +kernel)
theorem final_17_20 : Done [17,20,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_17_20 eirect_17_20) (NetStamp.Single.combine firect_17_20 girect_17_20)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_17_20 iirect_17_20) (NetStamp.Single.combine qirect_17_20 (NetStamp.Single.combine rirect_17_20 sirect_17_20)))) (by decide +kernel)
theorem final_17_22 : Done [17,22,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_17_22 (NetStamp.Single.combine eirect_17_22 firect_17_22)) (NetStamp.Single.combine (NetStamp.Single.combine girect_17_22 hirect_17_22) (NetStamp.Single.combine iirect_17_22 sirect_17_22))) (by decide +kernel)
theorem final_17_32 : Done [17,32,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_17_32 (NetStamp.Single.combine eirect_17_32 firect_17_32)) (NetStamp.Single.combine (NetStamp.Single.combine girect_17_32 hirect_17_32) (NetStamp.Single.combine iirect_17_32 rirect_17_32))) (by decide +kernel)
theorem final_17_41 : Done [17,41,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_17_41 eirect_17_41) (NetStamp.Single.combine firect_17_41 girect_17_41)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_17_41 iirect_17_41) (NetStamp.Single.combine qirect_17_41 rirect_17_41))) (by decide +kernel)
theorem final_17_67 : Done [17,67,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_17_67 (NetStamp.Single.combine eirect_17_67 firect_17_67)) (NetStamp.Single.combine (NetStamp.Single.combine girect_17_67 hirect_17_67) (NetStamp.Single.combine iirect_17_67 sirect_17_67))) (by decide +kernel)
theorem final_17_74 : Done [17,74,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_17_74 eirect_17_74) (NetStamp.Single.combine firect_17_74 girect_17_74)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_17_74 iirect_17_74) (NetStamp.Single.combine qirect_17_74 rirect_17_74))) (by decide +kernel)
theorem final_17_81 : Done [17,81,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_17_81 eirect_17_81) (NetStamp.Single.combine firect_17_81 girect_17_81)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_17_81 iirect_17_81) (NetStamp.Single.combine qirect_17_81 rirect_17_81))) (by decide +kernel)
theorem final_17_83 : Done [17,83,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_17_83 (NetStamp.Single.combine eirect_17_83 firect_17_83)) (NetStamp.Single.combine (NetStamp.Single.combine girect_17_83 hirect_17_83) (NetStamp.Single.combine iirect_17_83 rirect_17_83))) (by decide +kernel)
theorem final_17_92 : Done [17,92,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_17_92 eirect_17_92) (NetStamp.Single.combine firect_17_92 girect_17_92)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_17_92 iirect_17_92) (NetStamp.Single.combine qirect_17_92 rirect_17_92))) (by decide +kernel)
theorem final_17_93 : Done [17,93,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_17_93 eirect_17_93) (NetStamp.Single.combine firect_17_93 girect_17_93)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_17_93 iirect_17_93) (NetStamp.Single.combine qirect_17_93 (NetStamp.Single.combine rirect_17_93 sirect_17_93)))) (by decide +kernel)
theorem final_17_97 : Done [17,97,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_17_97 eirect_17_97) (NetStamp.Single.combine firect_17_97 girect_17_97)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_17_97 iirect_17_97) (NetStamp.Single.combine qirect_17_97 rirect_17_97))) (by decide +kernel)
theorem final_17_100 : Done [17,100,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_17_100 eirect_17_100) (NetStamp.Single.combine firect_17_100 girect_17_100)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_17_100 iirect_17_100) (NetStamp.Single.combine qirect_17_100 (NetStamp.Single.combine rirect_17_100 sirect_17_100)))) (by decide +kernel)
theorem final_17_113 : Done [17,113,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_17_113 (NetStamp.Single.combine eirect_17_113 firect_17_113)) (NetStamp.Single.combine (NetStamp.Single.combine girect_17_113 hirect_17_113) (NetStamp.Single.combine iirect_17_113 rirect_17_113))) (by decide +kernel)
theorem final_17_114 : Done [17,114,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_17_114 eirect_17_114) (NetStamp.Single.combine firect_17_114 girect_17_114)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_17_114 iirect_17_114) (NetStamp.Single.combine qirect_17_114 rirect_17_114))) (by decide +kernel)
theorem final_17_116 : Done [17,116,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_17_116 eirect_17_116) (NetStamp.Single.combine firect_17_116 girect_17_116)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_17_116 iirect_17_116) (NetStamp.Single.combine qirect_17_116 (NetStamp.Single.combine rirect_17_116 sirect_17_116)))) (by decide +kernel)
theorem final_17_124 : Done [17,124,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_17_124 eirect_17_124) (NetStamp.Single.combine firect_17_124 girect_17_124)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_17_124 iirect_17_124) (NetStamp.Single.combine rirect_17_124 sirect_17_124))) (by decide +kernel)
theorem row17 : RowOk 17 targets17 :=
  (attach defghiquDone_17_8 (attach final_17_10 (attach defghiquDone_17_11 (attach defghiquDone_17_12 (attach final_17_16 (attach final_17_20 (attach final_17_22 (attach defghiquDone_17_28 (attach defghiquDone_17_31 (attach final_17_32 (attach defghiquDone_17_34 (attach defghiquDone_17_36 (attach defghiquDone_17_37 (attach defghiquDone_17_38 (attach defghiquDone_17_40 (attach final_17_41 (attach defghiquDone_17_43 (attach defghiquDone_17_46 (attach defghiquDone_17_47 (attach defghiquDone_17_48 (attach defghiquDone_17_52 (attach defghiquDone_17_53 (attach defghiquDone_17_55 (attach defghiquDone_17_56 (attach defghiquDone_17_57 (attach defghiquDone_17_58 (attach defghiquDone_17_61 (attach defghiquDone_17_63 (attach defghiquDone_17_64 (attach defghiquDone_17_65 (attach defghiquDone_17_66 (attach final_17_67 (attach defghiquDone_17_68 (attach defghiquDone_17_69 (attach defghiquDone_17_71 (attach defghiquDone_17_72 (attach defghiquDone_17_73 (attach final_17_74 (attach defghiquDone_17_76 (attach final_17_81 (attach final_17_83 (attach defghiquDone_17_86 (attach defghiquDone_17_88 (attach defghiquDone_17_89 (attach final_17_92 (attach final_17_93 (attach final_17_97 (attach defghiquDone_17_98 (attach final_17_100 (attach defghiquDone_17_102 (attach defghiquDone_17_106 (attach defghiquDone_17_107 (attach defghiquDone_17_108 (attach defghiquDone_17_111 (attach defghiquDone_17_112 (attach final_17_113 (attach final_17_114 (attach final_17_116 (attach defghiquDone_17_117 (attach defghiquDone_17_118 (attach defghiquDone_17_120 (attach final_17_124 rowNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem final_18_16 : Done [18,16,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_18_16 eirect_18_16) (NetStamp.Single.combine firect_18_16 girect_18_16)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_18_16 iirect_18_16) (NetStamp.Single.combine qirect_18_16 sirect_18_16))) (by decide +kernel)
theorem final_18_17 : Done [18,17,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_18_17 eirect_18_17) (NetStamp.Single.combine firect_18_17 girect_18_17)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_18_17 iirect_18_17) (NetStamp.Single.combine qirect_18_17 sirect_18_17))) (by decide +kernel)
theorem final_18_50 : Done [18,50,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_18_50 eirect_18_50) (NetStamp.Single.combine firect_18_50 girect_18_50)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_18_50 iirect_18_50) (NetStamp.Single.combine qirect_18_50 rirect_18_50))) (by decide +kernel)
theorem final_18_66 : Done [18,66,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_18_66 eirect_18_66) (NetStamp.Single.combine firect_18_66 girect_18_66)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_18_66 iirect_18_66) (NetStamp.Single.combine qirect_18_66 rirect_18_66))) (by decide +kernel)
theorem final_18_67 : Done [18,67,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_18_67 (NetStamp.Single.combine eirect_18_67 firect_18_67)) (NetStamp.Single.combine (NetStamp.Single.combine girect_18_67 hirect_18_67) (NetStamp.Single.combine qirect_18_67 rirect_18_67))) (by decide +kernel)
theorem final_18_77 : Done [18,77,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_18_77 (NetStamp.Single.combine eirect_18_77 firect_18_77)) (NetStamp.Single.combine (NetStamp.Single.combine girect_18_77 hirect_18_77) (NetStamp.Single.combine qirect_18_77 rirect_18_77))) (by decide +kernel)
theorem final_18_94 : Done [18,94,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_18_94 eirect_18_94) (NetStamp.Single.combine firect_18_94 girect_18_94)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_18_94 iirect_18_94) (NetStamp.Single.combine qirect_18_94 rirect_18_94))) (by decide +kernel)
theorem final_18_100 : Done [18,100,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_18_100 (NetStamp.Single.combine eirect_18_100 firect_18_100)) (NetStamp.Single.combine (NetStamp.Single.combine girect_18_100 hirect_18_100) (NetStamp.Single.combine qirect_18_100 rirect_18_100))) (by decide +kernel)
theorem row18 : RowOk 18 targets18 :=
  (attach defghiquDone_18_10 (attach defghiquDone_18_11 (attach final_18_16 (attach final_18_17 (attach final_18_50 (attach defghiquDone_18_51 (attach defghiquDone_18_52 (attach defghiquDone_18_53 (attach defghiquDone_18_55 (attach defghiquDone_18_60 (attach defghiquDone_18_61 (attach defghiquDone_18_65 (attach final_18_66 (attach final_18_67 (attach defghiquDone_18_76 (attach final_18_77 (attach defghiquDone_18_78 (attach defghiquDone_18_80 (attach defghiquDone_18_81 (attach defghiquDone_18_82 (attach defghiquDone_18_83 (attach defghiquDone_18_85 (attach defghiquDone_18_86 (attach defghiquDone_18_87 (attach defghiquDone_18_88 (attach defghiquDone_18_89 (attach defghiquDone_18_90 (attach defghiquDone_18_92 (attach defghiquDone_18_93 (attach final_18_94 (attach defghiquDone_18_96 (attach defghiquDone_18_97 (attach defghiquDone_18_98 (attach final_18_100 (attach defghiquDone_18_102 (attach defghiquDone_18_111 (attach defghiquDone_18_116 (attach defghiquDone_18_117 rowNil))))))))))))))))))))))))))))))))))))))

theorem row19 : RowOk 19 targets19 :=
  rowNil

theorem final_20_31 : Done [20,31,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_20_31 eirect_20_31) (NetStamp.Single.combine firect_20_31 girect_20_31)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_20_31 iirect_20_31) (NetStamp.Single.combine qirect_20_31 rirect_20_31))) (by decide +kernel)
theorem final_20_32 : Done [20,32,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_20_32 eirect_20_32) (NetStamp.Single.combine firect_20_32 girect_20_32)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_20_32 iirect_20_32) (NetStamp.Single.combine qirect_20_32 (NetStamp.Single.combine rirect_20_32 sirect_20_32)))) (by decide +kernel)
theorem final_20_35 : Done [20,35,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_20_35 eirect_20_35) (NetStamp.Single.combine firect_20_35 girect_20_35)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_20_35 iirect_20_35) (NetStamp.Single.combine rirect_20_35 sirect_20_35))) (by decide +kernel)
theorem final_20_40 : Done [20,40,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_20_40 eirect_20_40) (NetStamp.Single.combine firect_20_40 girect_20_40)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_20_40 iirect_20_40) (NetStamp.Single.combine qirect_20_40 (NetStamp.Single.combine rirect_20_40 sirect_20_40)))) (by decide +kernel)
theorem final_20_41 : Done [20,41,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_20_41 (NetStamp.Single.combine firect_20_41 girect_20_41)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_20_41 iirect_20_41) (NetStamp.Single.combine rirect_20_41 sirect_20_41))) (by decide +kernel)
theorem final_20_57 : Done [20,57,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_20_57 (NetStamp.Single.combine eirect_20_57 firect_20_57)) (NetStamp.Single.combine (NetStamp.Single.combine girect_20_57 hirect_20_57) (NetStamp.Single.combine qirect_20_57 rirect_20_57))) (by decide +kernel)
theorem final_20_67 : Done [20,67,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_20_67 firect_20_67) (NetStamp.Single.combine girect_20_67 hirect_20_67)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_20_67 qirect_20_67) (NetStamp.Single.combine rirect_20_67 sirect_20_67))) (by decide +kernel)
theorem final_20_80 : Done [20,80,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_20_80 eirect_20_80) (NetStamp.Single.combine firect_20_80 girect_20_80)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_20_80 iirect_20_80) (NetStamp.Single.combine rirect_20_80 sirect_20_80))) (by decide +kernel)
theorem final_20_83 : Done [20,83,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_20_83 eirect_20_83) (NetStamp.Single.combine firect_20_83 girect_20_83)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_20_83 iirect_20_83) (NetStamp.Single.combine rirect_20_83 sirect_20_83))) (by decide +kernel)
theorem final_20_85 : Done [20,85,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_20_85 eirect_20_85) (NetStamp.Single.combine firect_20_85 girect_20_85)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_20_85 iirect_20_85) (NetStamp.Single.combine qirect_20_85 (NetStamp.Single.combine rirect_20_85 sirect_20_85)))) (by decide +kernel)
theorem final_20_87 : Done [20,87,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_20_87 firect_20_87) (NetStamp.Single.combine girect_20_87 hirect_20_87)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_20_87 qirect_20_87) (NetStamp.Single.combine rirect_20_87 (NetStamp.Single.combine sirect_20_87 uirect_20_87)))) (by decide +kernel)
theorem final_20_88 : Done [20,88,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_20_88 eirect_20_88) (NetStamp.Single.combine firect_20_88 girect_20_88)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_20_88 iirect_20_88) (NetStamp.Single.combine qirect_20_88 rirect_20_88))) (by decide +kernel)
theorem final_20_90 : Done [20,90,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_20_90 (NetStamp.Single.combine firect_20_90 girect_20_90)) (NetStamp.Single.combine hirect_20_90 (NetStamp.Single.combine rirect_20_90 sirect_20_90))) (by decide +kernel)
theorem final_20_92 : Done [20,92,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_20_92 eirect_20_92) (NetStamp.Single.combine firect_20_92 girect_20_92)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_20_92 iirect_20_92) (NetStamp.Single.combine qirect_20_92 (NetStamp.Single.combine rirect_20_92 sirect_20_92)))) (by decide +kernel)
theorem final_20_93 : Done [20,93,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_20_93 (NetStamp.Single.combine firect_20_93 girect_20_93)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_20_93 iirect_20_93) (NetStamp.Single.combine rirect_20_93 sirect_20_93))) (by decide +kernel)
theorem final_20_100 : Done [20,100,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine eirect_20_100 (NetStamp.Single.combine firect_20_100 girect_20_100)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_20_100 iirect_20_100) (NetStamp.Single.combine qirect_20_100 rirect_20_100))) (by decide +kernel)
theorem row20 : RowOk 20 targets20 :=
  (attach defghiquDone_20_30 (attach final_20_31 (attach final_20_32 (attach final_20_35 (attach defghiquDone_20_36 (attach defghiquDone_20_37 (attach final_20_40 (attach final_20_41 (attach final_20_57 (attach defghiquDone_20_60 (attach final_20_67 (attach final_20_80 (attach final_20_83 (attach final_20_85 (attach final_20_87 (attach final_20_88 (attach final_20_90 (attach final_20_92 (attach final_20_93 (attach final_20_100 (attach defghiquDone_20_120 rowNil)))))))))))))))))))))

theorem row21 : RowOk 21 targets21 :=
  rowNil

theorem row22 : RowOk 22 targets22 :=
  rowNil

theorem row23 : RowOk 23 targets23 :=
  rowNil

theorem row24 : RowOk 24 targets24 :=
  rowNil

theorem row25 : RowOk 25 targets25 :=
  rowNil

theorem row26 : RowOk 26 targets26 :=
  rowNil

theorem row27 : RowOk 27 targets27 :=
  rowNil

theorem row28 : RowOk 28 targets28 :=
  rowNil

theorem row29 : RowOk 29 targets29 :=
  rowNil

theorem row30 : RowOk 30 targets30 :=
  (attach defghiquDone_30_32 (attach defghiquDone_30_38 (attach defghiquDone_30_41 (attach defghiquDone_30_43 (attach defghiquDone_30_63 (attach defghiquDone_30_66 (attach defghiquDone_30_71 (attach defghiquDone_30_72 (attach defghiquDone_30_92 (attach defghiquDone_30_120 rowNil))))))))))

theorem final_31_41 : Done [31,41,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_31_41 eirect_31_41) (NetStamp.Single.combine firect_31_41 girect_31_41)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_31_41 iirect_31_41) (NetStamp.Single.combine rirect_31_41 sirect_31_41))) (by decide +kernel)
theorem final_31_43 : Done [31,43,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_31_43 (NetStamp.Single.combine eirect_31_43 firect_31_43)) (NetStamp.Single.combine girect_31_43 (NetStamp.Single.combine hirect_31_43 sirect_31_43))) (by decide +kernel)
theorem final_31_46 : Done [31,46,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_31_46 (NetStamp.Single.combine eirect_31_46 firect_31_46)) (NetStamp.Single.combine (NetStamp.Single.combine girect_31_46 hirect_31_46) (NetStamp.Single.combine qirect_31_46 sirect_31_46))) (by decide +kernel)
theorem final_31_61 : Done [31,61,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_31_61 (NetStamp.Single.combine eirect_31_61 firect_31_61)) (NetStamp.Single.combine (NetStamp.Single.combine girect_31_61 hirect_31_61) (NetStamp.Single.combine sirect_31_61 virect_31_61))) (by decide +kernel)
theorem final_31_66 : Done [31,66,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_31_66 eirect_31_66) (NetStamp.Single.combine firect_31_66 girect_31_66)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_31_66 iirect_31_66) (NetStamp.Single.combine qirect_31_66 (NetStamp.Single.combine rirect_31_66 sirect_31_66)))) (by decide +kernel)
theorem final_31_71 : Done [31,71,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_31_71 eirect_31_71) (NetStamp.Single.combine firect_31_71 girect_31_71)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_31_71 iirect_31_71) (NetStamp.Single.combine qirect_31_71 sirect_31_71))) (by decide +kernel)
theorem final_31_93 : Done [31,93,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_31_93 (NetStamp.Single.combine eirect_31_93 firect_31_93)) (NetStamp.Single.combine (NetStamp.Single.combine girect_31_93 hirect_31_93) (NetStamp.Single.combine rirect_31_93 sirect_31_93))) (by decide +kernel)
theorem row31 : RowOk 31 targets31 :=
  (attach defghiquDone_31_36 (attach defghiquDone_31_37 (attach defghiquDone_31_38 (attach final_31_41 (attach final_31_43 (attach final_31_46 (attach final_31_61 (attach defghiquDone_31_63 (attach final_31_66 (attach defghiquDone_31_67 (attach defghiquDone_31_68 (attach final_31_71 (attach defghiquDone_31_72 (attach defghiquDone_31_73 (attach final_31_93 (attach defghiquDone_31_98 (attach defghiquDone_31_120 rowNil)))))))))))))))))

theorem final_32_40 : Done [32,40,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_32_40 (NetStamp.Single.combine eirect_32_40 firect_32_40)) (NetStamp.Single.combine girect_32_40 (NetStamp.Single.combine hirect_32_40 rirect_32_40))) (by decide +kernel)
theorem final_32_42 : Done [32,42,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_32_42 eirect_32_42) (NetStamp.Single.combine firect_32_42 girect_32_42)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_32_42 iirect_32_42) (NetStamp.Single.combine rirect_32_42 sirect_32_42))) (by decide +kernel)
theorem final_32_66 : Done [32,66,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_32_66 (NetStamp.Single.combine eirect_32_66 firect_32_66)) (NetStamp.Single.combine (NetStamp.Single.combine girect_32_66 hirect_32_66) (NetStamp.Single.combine iirect_32_66 rirect_32_66))) (by decide +kernel)
theorem final_32_67 : Done [32,67,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_32_67 (NetStamp.Single.combine eirect_32_67 firect_32_67)) (NetStamp.Single.combine girect_32_67 (NetStamp.Single.combine hirect_32_67 rirect_32_67))) (by decide +kernel)
theorem final_32_92 : Done [32,92,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_32_92 eirect_32_92) (NetStamp.Single.combine firect_32_92 virect_32_92)) (by decide +kernel)
theorem row32 : RowOk 32 targets32 :=
  (attach defghiquDone_32_35 (attach defghiquDone_32_36 (attach defghiquDone_32_37 (attach defghiquDone_32_38 (attach final_32_40 (attach final_32_42 (attach defghiquDone_32_46 (attach defghiquDone_32_47 (attach defghiquDone_32_60 (attach defghiquDone_32_61 (attach defghiquDone_32_65 (attach final_32_66 (attach final_32_67 (attach defghiquDone_32_68 (attach defghiquDone_32_72 (attach final_32_92 (attach defghiquDone_32_97 (attach defghiquDone_32_120 rowNil))))))))))))))))))

theorem row33 : RowOk 33 targets33 :=
  rowNil

theorem row34 : RowOk 34 targets34 :=
  rowNil

theorem final_35_61 : Done [35,61,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_35_61 (NetStamp.Single.combine eirect_35_61 firect_35_61)) (NetStamp.Single.combine (NetStamp.Single.combine girect_35_61 hirect_35_61) (NetStamp.Single.combine qirect_35_61 rirect_35_61))) (by decide +kernel)
theorem row35 : RowOk 35 targets35 :=
  (attach defghiquDone_35_46 (attach defghiquDone_35_56 (attach final_35_61 (attach defghiquDone_35_68 (attach defghiquDone_35_118 (attach defghiquDone_35_120 rowNil))))))

theorem row36 : RowOk 36 targets36 :=
  (attach defghiquDone_36_57 (attach defghiquDone_36_80 (attach defghiquDone_36_120 rowNil)))

theorem final_37_87 : Done [37,87,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_37_87 eirect_37_87) (NetStamp.Single.combine firect_37_87 girect_37_87)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_37_87 iirect_37_87) (NetStamp.Single.combine sirect_37_87 virect_37_87))) (by decide +kernel)
theorem final_37_112 : Done [37,112,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_37_112 eirect_37_112) (NetStamp.Single.combine firect_37_112 girect_37_112)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_37_112 iirect_37_112) (NetStamp.Single.combine sirect_37_112 virect_37_112))) (by decide +kernel)
theorem row37 : RowOk 37 targets37 :=
  (attach defghiquDone_37_61 (attach final_37_87 (attach defghiquDone_37_106 (attach final_37_112 (attach defghiquDone_37_120 rowNil)))))

theorem row38 : RowOk 38 targets38 :=
  rowNil

theorem row39 : RowOk 39 targets39 :=
  rowNil

theorem final_40_80 : Done [40,80,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_40_80 (NetStamp.Single.combine eirect_40_80 firect_40_80)) (NetStamp.Single.combine (NetStamp.Single.combine girect_40_80 hirect_40_80) (NetStamp.Single.combine qirect_40_80 rirect_40_80))) (by decide +kernel)
theorem row40 : RowOk 40 targets40 :=
  (attach defghiquDone_40_60 (attach final_40_80 (attach defghiquDone_40_120 rowNil)))

theorem row41 : RowOk 41 targets41 :=
  rowNil

theorem row42 : RowOk 42 targets42 :=
  rowNil

theorem row43 : RowOk 43 targets43 :=
  rowNil

theorem row44 : RowOk 44 targets44 :=
  rowNil

theorem row45 : RowOk 45 targets45 :=
  rowNil

theorem row46 : RowOk 46 targets46 :=
  rowNil

theorem row47 : RowOk 47 targets47 :=
  rowNil

theorem row48 : RowOk 48 targets48 :=
  rowNil

theorem row49 : RowOk 49 targets49 :=
  rowNil

theorem row50 : RowOk 50 targets50 :=
  rowNil

theorem row51 : RowOk 51 targets51 :=
  rowNil

theorem row52 : RowOk 52 targets52 :=
  rowNil

theorem row53 : RowOk 53 targets53 :=
  rowNil

theorem row54 : RowOk 54 targets54 :=
  rowNil

theorem row55 : RowOk 55 targets55 :=
  rowNil

theorem row56 : RowOk 56 targets56 :=
  rowNil

theorem row57 : RowOk 57 targets57 :=
  rowNil

theorem row58 : RowOk 58 targets58 :=
  rowNil

theorem row59 : RowOk 59 targets59 :=
  rowNil

theorem row60 : RowOk 60 targets60 :=
  (attach defghiquDone_60_120 rowNil)

theorem row61 : RowOk 61 targets61 :=
  rowNil

theorem row62 : RowOk 62 targets62 :=
  rowNil

theorem row63 : RowOk 63 targets63 :=
  rowNil

theorem row64 : RowOk 64 targets64 :=
  rowNil

theorem row65 : RowOk 65 targets65 :=
  rowNil

theorem row66 : RowOk 66 targets66 :=
  rowNil

theorem row67 : RowOk 67 targets67 :=
  rowNil

theorem row68 : RowOk 68 targets68 :=
  rowNil

theorem row69 : RowOk 69 targets69 :=
  rowNil

theorem row70 : RowOk 70 targets70 :=
  rowNil

theorem row71 : RowOk 71 targets71 :=
  rowNil

theorem row72 : RowOk 72 targets72 :=
  rowNil

theorem row73 : RowOk 73 targets73 :=
  rowNil

theorem row74 : RowOk 74 targets74 :=
  rowNil

theorem row75 : RowOk 75 targets75 :=
  rowNil

theorem row76 : RowOk 76 targets76 :=
  rowNil

theorem row77 : RowOk 77 targets77 :=
  rowNil

theorem row78 : RowOk 78 targets78 :=
  rowNil

theorem row79 : RowOk 79 targets79 :=
  rowNil

theorem row80 : RowOk 80 targets80 :=
  rowNil

theorem row81 : RowOk 81 targets81 :=
  rowNil

theorem row82 : RowOk 82 targets82 :=
  rowNil

theorem row83 : RowOk 83 targets83 :=
  rowNil

theorem row84 : RowOk 84 targets84 :=
  rowNil

theorem row85 : RowOk 85 targets85 :=
  (attach defghiquDone_85_56 (attach defghiquDone_85_63 (attach defghiquDone_85_68 (attach defghiquDone_85_98 (attach defghiquDone_85_106 (attach defghiquDone_85_120 rowNil))))))

theorem row86 : RowOk 86 targets86 :=
  rowNil

theorem final_87_112 : Done [87,112,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_87_112 eirect_87_112) (NetStamp.Single.combine firect_87_112 girect_87_112)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_87_112 iirect_87_112) (NetStamp.Single.combine sirect_87_112 virect_87_112))) (by decide +kernel)
theorem row87 : RowOk 87 targets87 :=
  (attach final_87_112 (attach defghiquDone_87_118 (attach defghiquDone_87_120 rowNil)))

theorem row88 : RowOk 88 targets88 :=
  (attach defghiquDone_88_40 (attach defghiquDone_88_67 rowNil))

theorem row89 : RowOk 89 targets89 :=
  rowNil

theorem final_90_61 : Done [90,61,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_90_61 eirect_90_61) (NetStamp.Single.combine firect_90_61 girect_90_61)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_90_61 iirect_90_61) (NetStamp.Single.combine qirect_90_61 sirect_90_61))) (by decide +kernel)
theorem final_90_81 : Done [90,81,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_90_81 eirect_90_81) (NetStamp.Single.combine firect_90_81 girect_90_81)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_90_81 qirect_90_81) (NetStamp.Single.combine rirect_90_81 sirect_90_81))) (by decide +kernel)
theorem final_90_86 : Done [90,86,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_90_86 (NetStamp.Single.combine eirect_90_86 firect_90_86)) (NetStamp.Single.combine (NetStamp.Single.combine girect_90_86 iirect_90_86) (NetStamp.Single.combine qirect_90_86 rirect_90_86))) (by decide +kernel)
theorem final_90_92 : Done [90,92,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_90_92 eirect_90_92) (NetStamp.Single.combine firect_90_92 girect_90_92)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_90_92 iirect_90_92) (NetStamp.Single.combine sirect_90_92 virect_90_92))) (by decide +kernel)
theorem row90 : RowOk 90 targets90 :=
  (attach defghiquDone_90_32 (attach defghiquDone_90_58 (attach final_90_61 (attach defghiquDone_90_72 (attach defghiquDone_90_73 (attach final_90_81 (attach defghiquDone_90_83 (attach final_90_86 (attach final_90_92 (attach defghiquDone_90_120 rowNil))))))))))

theorem row91 : RowOk 91 targets91 :=
  rowNil

theorem final_92_56 : Done [92,56,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_92_56 (NetStamp.Single.combine eirect_92_56 firect_92_56)) (NetStamp.Single.combine hirect_92_56 (NetStamp.Single.combine iirect_92_56 rirect_92_56))) (by decide +kernel)
theorem final_92_85 : Done [92,85,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_92_85 eirect_92_85) (NetStamp.Single.combine firect_92_85 girect_92_85)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_92_85 iirect_92_85) (NetStamp.Single.combine qirect_92_85 rirect_92_85))) (by decide +kernel)
theorem final_92_86 : Done [92,86,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_92_86 (NetStamp.Single.combine eirect_92_86 firect_92_86)) (NetStamp.Single.combine (NetStamp.Single.combine girect_92_86 iirect_92_86) (NetStamp.Single.combine qirect_92_86 rirect_92_86))) (by decide +kernel)
theorem final_92_87 : Done [92,87,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_92_87 eirect_92_87) (NetStamp.Single.combine firect_92_87 girect_92_87)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_92_87 iirect_92_87) (NetStamp.Single.combine qirect_92_87 (NetStamp.Single.combine rirect_92_87 sirect_92_87)))) (by decide +kernel)
theorem final_92_98 : Done [92,98,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_92_98 eirect_92_98) (NetStamp.Single.combine firect_92_98 girect_92_98)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_92_98 iirect_92_98) (NetStamp.Single.combine qirect_92_98 rirect_92_98))) (by decide +kernel)
theorem row92 : RowOk 92 targets92 :=
  (attach defghiquDone_92_47 (attach defghiquDone_92_55 (attach final_92_56 (attach defghiquDone_92_57 (attach defghiquDone_92_60 (attach defghiquDone_92_63 (attach defghiquDone_92_72 (attach defghiquDone_92_80 (attach defghiquDone_92_82 (attach final_92_85 (attach final_92_86 (attach final_92_87 (attach defghiquDone_92_88 (attach defghiquDone_92_97 (attach final_92_98 (attach defghiquDone_92_120 rowNil))))))))))))))))

theorem final_93_46 : Done [93,46,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_93_46 (NetStamp.Single.combine eirect_93_46 firect_93_46)) (NetStamp.Single.combine (NetStamp.Single.combine girect_93_46 hirect_93_46) (NetStamp.Single.combine qirect_93_46 rirect_93_46))) (by decide +kernel)
theorem final_93_56 : Done [93,56,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_93_56 (NetStamp.Single.combine eirect_93_56 firect_93_56)) (NetStamp.Single.combine (NetStamp.Single.combine girect_93_56 hirect_93_56) (NetStamp.Single.combine iirect_93_56 rirect_93_56))) (by decide +kernel)
theorem final_93_57 : Done [93,57,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_93_57 eirect_93_57) (NetStamp.Single.combine firect_93_57 girect_93_57)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_93_57 iirect_93_57) (NetStamp.Single.combine qirect_93_57 rirect_93_57))) (by decide +kernel)
theorem final_93_61 : Done [93,61,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_93_61 firect_93_61) (NetStamp.Single.combine girect_93_61 hirect_93_61)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_93_61 rirect_93_61) (NetStamp.Single.combine sirect_93_61 uirect_93_61))) (by decide +kernel)
theorem final_93_63 : Done [93,63,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine direct_93_63 (NetStamp.Single.combine eirect_93_63 firect_93_63)) (NetStamp.Single.combine (NetStamp.Single.combine girect_93_63 hirect_93_63) (NetStamp.Single.combine iirect_93_63 rirect_93_63))) (by decide +kernel)
theorem final_93_71 : Done [93,71,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_93_71 eirect_93_71) (NetStamp.Single.combine firect_93_71 girect_93_71)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_93_71 iirect_93_71) (NetStamp.Single.combine qirect_93_71 rirect_93_71))) (by decide +kernel)
theorem final_93_73 : Done [93,73,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_93_73 eirect_93_73) (NetStamp.Single.combine firect_93_73 girect_93_73)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_93_73 iirect_93_73) (NetStamp.Single.combine qirect_93_73 rirect_93_73))) (by decide +kernel)
theorem final_93_81 : Done [93,81,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_93_81 firect_93_81) (NetStamp.Single.combine girect_93_81 hirect_93_81)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_93_81 qirect_93_81) (NetStamp.Single.combine rirect_93_81 sirect_93_81))) (by decide +kernel)
theorem final_93_86 : Done [93,86,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_93_86 eirect_93_86) (NetStamp.Single.combine firect_93_86 girect_93_86)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_93_86 iirect_93_86) (NetStamp.Single.combine qirect_93_86 (NetStamp.Single.combine rirect_93_86 sirect_93_86)))) (by decide +kernel)
theorem final_93_87 : Done [93,87,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine eirect_93_87 firect_93_87) (NetStamp.Single.combine girect_93_87 hirect_93_87)) (NetStamp.Single.combine (NetStamp.Single.combine iirect_93_87 qirect_93_87) (NetStamp.Single.combine rirect_93_87 sirect_93_87))) (by decide +kernel)
theorem final_93_88 : Done [93,88,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_93_88 eirect_93_88) (NetStamp.Single.combine firect_93_88 girect_93_88)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_93_88 iirect_93_88) (NetStamp.Single.combine qirect_93_88 rirect_93_88))) (by decide +kernel)
theorem final_93_98 : Done [93,98,62] := finishOne (NetStamp.Single.combine (NetStamp.Single.combine (NetStamp.Single.combine direct_93_98 eirect_93_98) (NetStamp.Single.combine firect_93_98 girect_93_98)) (NetStamp.Single.combine (NetStamp.Single.combine hirect_93_98 iirect_93_98) (NetStamp.Single.combine qirect_93_98 (NetStamp.Single.combine rirect_93_98 sirect_93_98)))) (by decide +kernel)
theorem row93 : RowOk 93 targets93 :=
  (attach final_93_46 (attach final_93_56 (attach final_93_57 (attach defghiquDone_93_58 (attach final_93_61 (attach final_93_63 (attach final_93_71 (attach defghiquDone_93_72 (attach final_93_73 (attach final_93_81 (attach final_93_86 (attach final_93_87 (attach final_93_88 (attach final_93_98 (attach defghiquDone_93_120 rowNil)))))))))))))))

theorem row94 : RowOk 94 targets94 :=
  rowNil

theorem row95 : RowOk 95 targets95 :=
  rowNil

theorem row96 : RowOk 96 targets96 :=
  rowNil

theorem row97 : RowOk 97 targets97 :=
  rowNil

theorem row98 : RowOk 98 targets98 :=
  rowNil

theorem row99 : RowOk 99 targets99 :=
  rowNil

theorem row100 : RowOk 100 targets100 :=
  rowNil

theorem row101 : RowOk 101 targets101 :=
  rowNil

theorem row102 : RowOk 102 targets102 :=
  rowNil

theorem row103 : RowOk 103 targets103 :=
  rowNil

theorem row104 : RowOk 104 targets104 :=
  rowNil

theorem row105 : RowOk 105 targets105 :=
  rowNil

theorem row106 : RowOk 106 targets106 :=
  rowNil

theorem row107 : RowOk 107 targets107 :=
  rowNil

theorem row108 : RowOk 108 targets108 :=
  rowNil

theorem row109 : RowOk 109 targets109 :=
  rowNil

theorem row110 : RowOk 110 targets110 :=
  rowNil

theorem row111 : RowOk 111 targets111 :=
  rowNil

theorem row112 : RowOk 112 targets112 :=
  rowNil

theorem row113 : RowOk 113 targets113 :=
  rowNil

theorem row114 : RowOk 114 targets114 :=
  rowNil

theorem row115 : RowOk 115 targets115 :=
  rowNil

theorem row116 : RowOk 116 targets116 :=
  rowNil

theorem row117 : RowOk 117 targets117 :=
  rowNil

theorem row118 : RowOk 118 targets118 :=
  rowNil

theorem row119 : RowOk 119 targets119 :=
  rowNil

theorem row120 : RowOk 120 targets120 :=
  rowNil

theorem row121 : RowOk 121 targets121 :=
  rowNil

theorem row122 : RowOk 122 targets122 :=
  rowNil

theorem row123 : RowOk 123 targets123 :=
  rowNil

theorem row124 : RowOk 124 targets124 :=
  rowNil

theorem verified : BookOk targets := by
  unfold targets
  refine includeRow row0 ?_
  refine includeRow row1 ?_
  refine includeRow row2 ?_
  refine includeRow row3 ?_
  refine includeRow row4 ?_
  refine includeRow row5 ?_
  refine includeRow row6 ?_
  refine includeRow row7 ?_
  refine includeRow row8 ?_
  refine includeRow row9 ?_
  refine includeRow row10 ?_
  refine includeRow row11 ?_
  refine includeRow row12 ?_
  refine includeRow row13 ?_
  refine includeRow row14 ?_
  refine includeRow row15 ?_
  refine includeRow row16 ?_
  refine includeRow row17 ?_
  refine includeRow row18 ?_
  refine includeRow row19 ?_
  refine includeRow row20 ?_
  refine includeRow row21 ?_
  refine includeRow row22 ?_
  refine includeRow row23 ?_
  refine includeRow row24 ?_
  refine includeRow row25 ?_
  refine includeRow row26 ?_
  refine includeRow row27 ?_
  refine includeRow row28 ?_
  refine includeRow row29 ?_
  refine includeRow row30 ?_
  refine includeRow row31 ?_
  refine includeRow row32 ?_
  refine includeRow row33 ?_
  refine includeRow row34 ?_
  refine includeRow row35 ?_
  refine includeRow row36 ?_
  refine includeRow row37 ?_
  refine includeRow row38 ?_
  refine includeRow row39 ?_
  refine includeRow row40 ?_
  refine includeRow row41 ?_
  refine includeRow row42 ?_
  refine includeRow row43 ?_
  refine includeRow row44 ?_
  refine includeRow row45 ?_
  refine includeRow row46 ?_
  refine includeRow row47 ?_
  refine includeRow row48 ?_
  refine includeRow row49 ?_
  refine includeRow row50 ?_
  refine includeRow row51 ?_
  refine includeRow row52 ?_
  refine includeRow row53 ?_
  refine includeRow row54 ?_
  refine includeRow row55 ?_
  refine includeRow row56 ?_
  refine includeRow row57 ?_
  refine includeRow row58 ?_
  refine includeRow row59 ?_
  refine includeRow row60 ?_
  refine includeRow row61 ?_
  refine includeRow row62 ?_
  refine includeRow row63 ?_
  refine includeRow row64 ?_
  refine includeRow row65 ?_
  refine includeRow row66 ?_
  refine includeRow row67 ?_
  refine includeRow row68 ?_
  refine includeRow row69 ?_
  refine includeRow row70 ?_
  refine includeRow row71 ?_
  refine includeRow row72 ?_
  refine includeRow row73 ?_
  refine includeRow row74 ?_
  refine includeRow row75 ?_
  refine includeRow row76 ?_
  refine includeRow row77 ?_
  refine includeRow row78 ?_
  refine includeRow row79 ?_
  refine includeRow row80 ?_
  refine includeRow row81 ?_
  refine includeRow row82 ?_
  refine includeRow row83 ?_
  refine includeRow row84 ?_
  refine includeRow row85 ?_
  refine includeRow row86 ?_
  refine includeRow row87 ?_
  refine includeRow row88 ?_
  refine includeRow row89 ?_
  refine includeRow row90 ?_
  refine includeRow row91 ?_
  refine includeRow row92 ?_
  refine includeRow row93 ?_
  refine includeRow row94 ?_
  refine includeRow row95 ?_
  refine includeRow row96 ?_
  refine includeRow row97 ?_
  refine includeRow row98 ?_
  refine includeRow row99 ?_
  refine includeRow row100 ?_
  refine includeRow row101 ?_
  refine includeRow row102 ?_
  refine includeRow row103 ?_
  refine includeRow row104 ?_
  refine includeRow row105 ?_
  refine includeRow row106 ?_
  refine includeRow row107 ?_
  refine includeRow row108 ?_
  refine includeRow row109 ?_
  refine includeRow row110 ?_
  refine includeRow row111 ?_
  refine includeRow row112 ?_
  refine includeRow row113 ?_
  refine includeRow row114 ?_
  refine includeRow row115 ?_
  refine includeRow row116 ?_
  refine includeRow row117 ?_
  refine includeRow row118 ?_
  refine includeRow row119 ?_
  refine includeRow row120 ?_
  refine includeRow row121 ?_
  refine includeRow row122 ?_
  refine includeRow row123 ?_
  refine includeRow row124 ?_
  exact bookNil

theorem seats : ∀ x y, chosen x y = true → Done [x,y,62] := conclude verified

end Cube5.NormalSeats
#print axioms Cube5.NormalSeats.seats

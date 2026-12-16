import Cube5.NormalSeatsBank
namespace Cube5.NormalSeats
open CenterPushN
set_option maxRecDepth 28000
set_option maxHeartbeats 60000000

def RowOk (x : Cell) (ys : List Cell) : Prop := ∀ y ∈ ys, Done [x,y,62]

theorem attach {x y : Cell} {ys : List Cell} (one : Done [x,y,62]) (many : RowOk x ys) :
    RowOk x (y :: ys) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | h
  · exact one
  exact many i h

theorem rowNil {x : Cell} : RowOk x [] := fun _ h => False.elim (by simp at h)

abbrev Entries := List (Cell × List Cell)

def BookOk (ts : Entries) : Prop := ∀ t ∈ ts, RowOk t.1 t.2

theorem includeRow {x : Cell} {ys : List Cell} {ts : Entries} (one : RowOk x ys) (many : BookOk ts) :
    BookOk ((x,ys) :: ts) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | h
  · exact one
  exact many i h

theorem bookNil : BookOk [] := fun _ h => False.elim (by simp at h)

def targets0 : List Cell := []
def targets1 : List Cell := [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,35,36,37,38,39,41,43,44,46,48,49,61,63,65,66,67,68,69,71,72,73,74,96,98,99,120]
def targets2 : List Cell := [6,7,8,10,11,12,13,14,16,17,18,20,21,22,23,32,35,36,37,38,39,41,44,46,48,49,61,63,71,72,73,74,83,85,86,87,88,89,92,96,98,99,120]
def targets3 : List Cell := [5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,21,22,23,46,48,49,55,56,57,58,59,61,63,71,72,73,74,81,83,84,85,86,87,88,89,96,98,99,120]
def targets4 : List Cell := []
def targets5 : List Cell := [6,7,8,10,11,12,13,15,16,17,18,20,22,23,26,28,31,36,38,39,41,43,44,45,46,48,49,50,51,52,53,56,57,58,59,61,63,66,67,68,69,71,72,73,74,76,78,81,83,84,86,88,89,92,93,96,98,99,100,102,106,108,109,111,112,113,114,116,118,119,120,124]
def targets6 : List Cell := [7,8,10,12,13,18,20,26,27,28,30,31,32,34,35,36,37,38,39,40,41,42,43,44,46,47,48,50,51,52,53,55,56,57,58,60,63,65,68,100,102,106,107,108,112,113,118,120]
def targets7 : List Cell := [8,10,11,12,13,16,17,20,22,28,31,32,36,38,39,41,43,46,47,51,52,55,56,57,58,59,61,63,64,65,66,67,68,69,71,72,73,74,76,80,81,83,86,87,88,92,93,94,96,97,98,100,102,106,107,108,111,112,113,114,116,117,118,120,124]
def targets8 : List Cell := [10,28,30,31,32,35,36,37,40,50,52,57,58,60,61,65,66,76,80,81,82,86,90,100,106,112,120]
def targets9 : List Cell := []
def targets10 : List Cell := [12,20,22,31,32,36,38,41,43,46,48,52,56,57,58,61,63,66,67,68,71,72,73,74,81,83,86,88,92,93,96,98,100,106,108,111,112,113,114,116,118,120,124]
def targets11 : List Cell := []
def targets12 : List Cell := [31,32,35,36,37,40,52,55,57,58,60,65,66,67,80,85,87,88,92,93,100,112,120]
def targets13 : List Cell := []
def targets14 : List Cell := []
def targets15 : List Cell := [6,7,8,10,11,12,13,16,17,18,20,21,22,26,28,31,32,36,38,39,41,43,44,46,48,49,50,51,52,53,56,57,58,59,61,63,66,67,68,69,71,72,73,74,76,78,81,83,84,86,88,89,93,95,96,98,99,100,102,106,108,111,112,113,114,116,118,119,120,124]
def targets16 : List Cell := [10,30,38,40,42,43,50,52,55,58,60,63,66,67,76,80,85,87,88,90,92,93,100,112,118,120]
def targets17 : List Cell := [8,10,11,12,16,20,22,28,31,32,34,36,37,38,40,41,43,46,47,48,52,53,55,56,57,58,61,63,64,65,66,67,68,69,71,72,73,74,76,81,83,86,88,89,92,93,97,98,100,102,106,107,108,111,112,113,114,116,117,118,120,124]
def targets18 : List Cell := [10,11,16,17,50,51,52,53,55,60,61,65,66,67,76,77,78,80,81,82,83,85,86,87,88,89,90,92,93,94,96,97,98,100,102,111,116,117]
def targets19 : List Cell := []
def targets20 : List Cell := [30,31,32,35,36,37,40,41,57,60,67,80,83,85,87,88,90,92,93,100,120]
def targets21 : List Cell := []
def targets22 : List Cell := []
def targets23 : List Cell := []
def targets24 : List Cell := []
def targets25 : List Cell := []
def targets26 : List Cell := []
def targets27 : List Cell := []
def targets28 : List Cell := []
def targets29 : List Cell := []
def targets30 : List Cell := [32,38,41,43,63,66,71,72,92,120]
def targets31 : List Cell := [36,37,38,41,43,46,61,63,66,67,68,71,72,73,93,98,120]
def targets32 : List Cell := [35,36,37,38,40,42,46,47,60,61,65,66,67,68,72,92,97,120]
def targets33 : List Cell := []
def targets34 : List Cell := []
def targets35 : List Cell := [46,56,61,68,118,120]
def targets36 : List Cell := [57,80,120]
def targets37 : List Cell := [61,87,106,112,120]
def targets38 : List Cell := []
def targets39 : List Cell := []
def targets40 : List Cell := [60,80,120]
def targets41 : List Cell := []
def targets42 : List Cell := []
def targets43 : List Cell := []
def targets44 : List Cell := []
def targets45 : List Cell := []
def targets46 : List Cell := []
def targets47 : List Cell := []
def targets48 : List Cell := []
def targets49 : List Cell := []
def targets50 : List Cell := []
def targets51 : List Cell := []
def targets52 : List Cell := []
def targets53 : List Cell := []
def targets54 : List Cell := []
def targets55 : List Cell := []
def targets56 : List Cell := []
def targets57 : List Cell := []
def targets58 : List Cell := []
def targets59 : List Cell := []
def targets60 : List Cell := [120]
def targets61 : List Cell := []
def targets62 : List Cell := []
def targets63 : List Cell := []
def targets64 : List Cell := []
def targets65 : List Cell := []
def targets66 : List Cell := []
def targets67 : List Cell := []
def targets68 : List Cell := []
def targets69 : List Cell := []
def targets70 : List Cell := []
def targets71 : List Cell := []
def targets72 : List Cell := []
def targets73 : List Cell := []
def targets74 : List Cell := []
def targets75 : List Cell := []
def targets76 : List Cell := []
def targets77 : List Cell := []
def targets78 : List Cell := []
def targets79 : List Cell := []
def targets80 : List Cell := []
def targets81 : List Cell := []
def targets82 : List Cell := []
def targets83 : List Cell := []
def targets84 : List Cell := []
def targets85 : List Cell := [56,63,68,98,106,120]
def targets86 : List Cell := []
def targets87 : List Cell := [112,118,120]
def targets88 : List Cell := [40,67]
def targets89 : List Cell := []
def targets90 : List Cell := [32,58,61,72,73,81,83,86,92,120]
def targets91 : List Cell := []
def targets92 : List Cell := [47,55,56,57,60,63,72,80,82,85,86,87,88,97,98,120]
def targets93 : List Cell := [46,56,57,58,61,63,71,72,73,81,86,87,88,98,120]
def targets94 : List Cell := []
def targets95 : List Cell := []
def targets96 : List Cell := []
def targets97 : List Cell := []
def targets98 : List Cell := []
def targets99 : List Cell := []
def targets100 : List Cell := []
def targets101 : List Cell := []
def targets102 : List Cell := []
def targets103 : List Cell := []
def targets104 : List Cell := []
def targets105 : List Cell := []
def targets106 : List Cell := []
def targets107 : List Cell := []
def targets108 : List Cell := []
def targets109 : List Cell := []
def targets110 : List Cell := []
def targets111 : List Cell := []
def targets112 : List Cell := []
def targets113 : List Cell := []
def targets114 : List Cell := []
def targets115 : List Cell := []
def targets116 : List Cell := []
def targets117 : List Cell := []
def targets118 : List Cell := []
def targets119 : List Cell := []
def targets120 : List Cell := []
def targets121 : List Cell := []
def targets122 : List Cell := []
def targets123 : List Cell := []
def targets124 : List Cell := []

def targets : Entries := [
  (0,targets0),
  (1,targets1),
  (2,targets2),
  (3,targets3),
  (4,targets4),
  (5,targets5),
  (6,targets6),
  (7,targets7),
  (8,targets8),
  (9,targets9),
  (10,targets10),
  (11,targets11),
  (12,targets12),
  (13,targets13),
  (14,targets14),
  (15,targets15),
  (16,targets16),
  (17,targets17),
  (18,targets18),
  (19,targets19),
  (20,targets20),
  (21,targets21),
  (22,targets22),
  (23,targets23),
  (24,targets24),
  (25,targets25),
  (26,targets26),
  (27,targets27),
  (28,targets28),
  (29,targets29),
  (30,targets30),
  (31,targets31),
  (32,targets32),
  (33,targets33),
  (34,targets34),
  (35,targets35),
  (36,targets36),
  (37,targets37),
  (38,targets38),
  (39,targets39),
  (40,targets40),
  (41,targets41),
  (42,targets42),
  (43,targets43),
  (44,targets44),
  (45,targets45),
  (46,targets46),
  (47,targets47),
  (48,targets48),
  (49,targets49),
  (50,targets50),
  (51,targets51),
  (52,targets52),
  (53,targets53),
  (54,targets54),
  (55,targets55),
  (56,targets56),
  (57,targets57),
  (58,targets58),
  (59,targets59),
  (60,targets60),
  (61,targets61),
  (62,targets62),
  (63,targets63),
  (64,targets64),
  (65,targets65),
  (66,targets66),
  (67,targets67),
  (68,targets68),
  (69,targets69),
  (70,targets70),
  (71,targets71),
  (72,targets72),
  (73,targets73),
  (74,targets74),
  (75,targets75),
  (76,targets76),
  (77,targets77),
  (78,targets78),
  (79,targets79),
  (80,targets80),
  (81,targets81),
  (82,targets82),
  (83,targets83),
  (84,targets84),
  (85,targets85),
  (86,targets86),
  (87,targets87),
  (88,targets88),
  (89,targets89),
  (90,targets90),
  (91,targets91),
  (92,targets92),
  (93,targets93),
  (94,targets94),
  (95,targets95),
  (96,targets96),
  (97,targets97),
  (98,targets98),
  (99,targets99),
  (100,targets100),
  (101,targets101),
  (102,targets102),
  (103,targets103),
  (104,targets104),
  (105,targets105),
  (106,targets106),
  (107,targets107),
  (108,targets108),
  (109,targets109),
  (110,targets110),
  (111,targets111),
  (112,targets112),
  (113,targets113),
  (114,targets114),
  (115,targets115),
  (116,targets116),
  (117,targets117),
  (118,targets118),
  (119,targets119),
  (120,targets120),
  (121,targets121),
  (122,targets122),
  (123,targets123),
  (124,targets124)]

private theorem exactList : ∀ x : Cell, ∃ t ∈ targets, t.1 = x ∧
    ∀ y : Cell, chosen x y = true → y ∈ t.2 := by decide +kernel

theorem conclude (all : BookOk targets) : Seats := by
  intro x y good
  obtain ⟨t,mem,e,w⟩ := exactList x
  have saved := all t mem y (w y good)
  rwa [e] at saved

end Cube5.NormalSeats
#print axioms Cube5.NormalSeats.conclude

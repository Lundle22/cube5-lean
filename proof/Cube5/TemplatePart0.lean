import Cube5.PatternBinary

namespace Cube5.Pattern

def game0 : Targets := []
theorem proof0 : Guarded game0 := Guarded.empty
def game1 : Targets := [[0, 1]]
theorem proof1 : Guarded game1 := Guarded.pair (by decide)
def game2 : Targets := [[0, 1, 2], [2, 3]]
set_option maxHeartbeats 5000000 in
theorem proof2 : Guarded game2 := Binary.certify game2 [
  ⟨0, 2, game0, [], proof0⟩,
  ⟨1, 2, game0, [], proof0⟩,
  ⟨2, 3, game1, [0, 1], proof1⟩,
  ⟨3, 2, game0, [], proof0⟩] (by decide +kernel)

def game3 : Targets := [[0, 1], [2, 3]]
set_option maxHeartbeats 5000000 in
theorem proof3 : Guarded game3 := Binary.certify game3 [
  ⟨0, 1, game1, [2, 3], proof1⟩,
  ⟨1, 0, game1, [2, 3], proof1⟩,
  ⟨2, 3, game1, [0, 1], proof1⟩,
  ⟨3, 2, game1, [0, 1], proof1⟩] (by decide +kernel)

def game4 : Targets := [[0, 1, 2], [2, 3, 4]]
set_option maxHeartbeats 5000000 in
theorem proof4 : Guarded game4 := Binary.certify game4 [
  ⟨0, 2, game0, [], proof0⟩,
  ⟨1, 2, game0, [], proof0⟩,
  ⟨2, 0, game1, [3, 4], proof1⟩,
  ⟨3, 2, game0, [], proof0⟩,
  ⟨4, 2, game0, [], proof0⟩] (by decide +kernel)

def game5 : Targets := [[0, 1, 2]]
set_option maxHeartbeats 5000000 in
theorem proof5 : Guarded game5 := Binary.certify game5 [
  ⟨0, 1, game0, [], proof0⟩,
  ⟨1, 0, game0, [], proof0⟩,
  ⟨2, 0, game0, [], proof0⟩] (by decide +kernel)

def game6 : Targets := [[0, 1, 2], [3, 4], [2, 4, 5]]
set_option maxHeartbeats 5000000 in
theorem proof6 : Guarded game6 := Binary.certify game6 [
  ⟨0, 2, game1, [3, 4], proof1⟩,
  ⟨1, 2, game1, [3, 4], proof1⟩,
  ⟨2, 4, game1, [0, 1], proof1⟩,
  ⟨3, 4, game5, [0, 1, 2], proof5⟩,
  ⟨4, 3, game2, [0, 1, 2, 5], proof2⟩,
  ⟨5, 2, game1, [3, 4], proof1⟩] (by decide +kernel)

def game7 : Targets := [[0, 1, 2], [3, 4], [2, 5, 6], [4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof7 : Guarded game7 := Binary.certify game7 [
  ⟨0, 2, game2, [6, 7, 4, 3], proof2⟩,
  ⟨1, 2, game2, [6, 7, 4, 3], proof2⟩,
  ⟨2, 4, game3, [0, 1, 5, 6], proof3⟩,
  ⟨3, 4, game4, [0, 1, 2, 5, 6], proof4⟩,
  ⟨4, 3, game6, [0, 1, 2, 7, 6, 5], proof6⟩,
  ⟨5, 2, game2, [6, 7, 4, 3], proof2⟩,
  ⟨6, 4, game2, [0, 1, 2, 5], proof2⟩,
  ⟨7, 4, game4, [0, 1, 2, 5, 6], proof4⟩] (by decide +kernel)

def game8 : Targets := [[0, 1, 2], [3, 4, 5], [2, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof8 : Guarded game8 := Binary.certify game8 [
  ⟨0, 2, game5, [3, 4, 5], proof5⟩,
  ⟨1, 2, game5, [3, 4, 5], proof5⟩,
  ⟨2, 5, game1, [0, 1], proof1⟩,
  ⟨3, 2, game1, [4, 5], proof1⟩,
  ⟨4, 2, game1, [3, 5], proof1⟩,
  ⟨5, 2, game1, [3, 4], proof1⟩,
  ⟨6, 2, game5, [3, 4, 5], proof5⟩] (by decide +kernel)

def game9 : Targets := [[0, 1], [2, 3, 4]]
set_option maxHeartbeats 5000000 in
theorem proof9 : Guarded game9 := Binary.certify game9 [
  ⟨0, 1, game5, [2, 3, 4], proof5⟩,
  ⟨1, 0, game5, [2, 3, 4], proof5⟩,
  ⟨2, 0, game1, [3, 4], proof1⟩,
  ⟨3, 0, game1, [2, 4], proof1⟩,
  ⟨4, 0, game1, [2, 3], proof1⟩] (by decide +kernel)

def game10 : Targets := [[0, 1], [2, 3, 4], [5, 6, 7], [4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof10 : Guarded game10 := Binary.certify game10 [
  ⟨0, 1, game8, [2, 3, 4, 5, 6, 7, 8], proof8⟩,
  ⟨1, 0, game8, [2, 3, 4, 5, 6, 7, 8], proof8⟩,
  ⟨2, 4, game9, [0, 1, 5, 6, 7], proof9⟩,
  ⟨3, 4, game9, [0, 1, 5, 6, 7], proof9⟩,
  ⟨4, 7, game3, [0, 1, 2, 3], proof3⟩,
  ⟨5, 4, game3, [0, 1, 6, 7], proof3⟩,
  ⟨6, 4, game3, [0, 1, 5, 7], proof3⟩,
  ⟨7, 4, game3, [0, 1, 5, 6], proof3⟩,
  ⟨8, 4, game9, [0, 1, 5, 6, 7], proof9⟩] (by decide +kernel)

def game11 : Targets := [[0, 1], [2, 3, 4], [4, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof11 : Guarded game11 := Binary.certify game11 [
  ⟨0, 1, game4, [2, 3, 4, 5, 6], proof4⟩,
  ⟨1, 0, game4, [2, 3, 4, 5, 6], proof4⟩,
  ⟨2, 4, game1, [0, 1], proof1⟩,
  ⟨3, 4, game1, [0, 1], proof1⟩,
  ⟨4, 0, game3, [2, 3, 5, 6], proof3⟩,
  ⟨5, 4, game1, [0, 1], proof1⟩,
  ⟨6, 4, game1, [0, 1], proof1⟩] (by decide +kernel)

def game12 : Targets := [[0, 1, 2], [2, 3, 4], [5, 6, 7], [7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof12 : Guarded game12 := Binary.certify game12 [
  ⟨0, 2, game2, [5, 6, 7, 8], proof2⟩,
  ⟨1, 2, game2, [5, 6, 7, 8], proof2⟩,
  ⟨2, 7, game3, [0, 1, 3, 4], proof3⟩,
  ⟨3, 2, game2, [5, 6, 7, 8], proof2⟩,
  ⟨4, 2, game2, [5, 6, 7, 8], proof2⟩,
  ⟨5, 7, game4, [0, 1, 2, 3, 4], proof4⟩,
  ⟨6, 7, game4, [0, 1, 2, 3, 4], proof4⟩,
  ⟨7, 8, game11, [5, 6, 0, 1, 2, 3, 4], proof11⟩,
  ⟨8, 7, game4, [0, 1, 2, 3, 4], proof4⟩] (by decide +kernel)

def game13 : Targets := [[0, 1, 2], [3, 4, 5], [2, 6, 7], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof13 : Guarded game13 := Binary.certify game13 [
  ⟨0, 2, game4, [3, 4, 5, 7, 8], proof4⟩,
  ⟨1, 2, game4, [3, 4, 5, 7, 8], proof4⟩,
  ⟨2, 5, game3, [0, 1, 6, 7], proof3⟩,
  ⟨3, 2, game2, [7, 8, 5, 4], proof2⟩,
  ⟨4, 2, game2, [7, 8, 5, 3], proof2⟩,
  ⟨5, 2, game3, [3, 4, 7, 8], proof3⟩,
  ⟨6, 2, game4, [3, 4, 5, 7, 8], proof4⟩,
  ⟨7, 2, game2, [3, 4, 5, 8], proof2⟩,
  ⟨8, 2, game2, [3, 4, 5, 7], proof2⟩] (by decide +kernel)

def game14 : Targets := [[0, 1, 2, 3], [3, 4]]
set_option maxHeartbeats 5000000 in
theorem proof14 : Guarded game14 := Binary.certify game14 [
  ⟨0, 3, game0, [], proof0⟩,
  ⟨1, 3, game0, [], proof0⟩,
  ⟨2, 3, game0, [], proof0⟩,
  ⟨3, 4, game5, [0, 1, 2], proof5⟩,
  ⟨4, 3, game0, [], proof0⟩] (by decide +kernel)

def game15 : Targets := [[0, 1, 2], [3, 4, 5, 6], [5, 7], [2, 6, 8]]
set_option maxHeartbeats 5000000 in
theorem proof15 : Guarded game15 := Binary.certify game15 [
  ⟨0, 2, game14, [3, 4, 6, 5, 7], proof14⟩,
  ⟨1, 2, game14, [3, 4, 6, 5, 7], proof14⟩,
  ⟨2, 5, game3, [0, 1, 6, 8], proof3⟩,
  ⟨3, 2, game2, [4, 6, 5, 7], proof2⟩,
  ⟨4, 2, game2, [3, 6, 5, 7], proof2⟩,
  ⟨5, 7, game8, [0, 1, 2, 3, 4, 6, 8], proof8⟩,
  ⟨6, 2, game2, [3, 4, 5, 7], proof2⟩,
  ⟨7, 5, game4, [0, 1, 2, 6, 8], proof4⟩,
  ⟨8, 2, game14, [3, 4, 6, 5, 7], proof14⟩] (by decide +kernel)

def game16 : Targets := [[0, 1, 2], [2, 3, 4, 5], [5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof16 : Guarded game16 := Binary.certify game16 [
  ⟨0, 2, game1, [5, 6], proof1⟩,
  ⟨1, 2, game1, [5, 6], proof1⟩,
  ⟨2, 5, game1, [0, 1], proof1⟩,
  ⟨3, 2, game1, [5, 6], proof1⟩,
  ⟨4, 2, game1, [5, 6], proof1⟩,
  ⟨5, 6, game4, [0, 1, 2, 3, 4], proof4⟩,
  ⟨6, 5, game5, [0, 1, 2], proof5⟩] (by decide +kernel)

def game17 : Targets := [[0, 1], [2, 3, 4], [4, 5, 6, 7], [7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof17 : Guarded game17 := Binary.certify game17 [
  ⟨0, 1, game16, [2, 3, 4, 5, 6, 7, 8], proof16⟩,
  ⟨1, 0, game16, [2, 3, 4, 5, 6, 7, 8], proof16⟩,
  ⟨2, 4, game3, [0, 1, 7, 8], proof3⟩,
  ⟨3, 4, game3, [0, 1, 7, 8], proof3⟩,
  ⟨4, 7, game3, [0, 1, 2, 3], proof3⟩,
  ⟨5, 4, game3, [0, 1, 7, 8], proof3⟩,
  ⟨6, 4, game3, [0, 1, 7, 8], proof3⟩,
  ⟨7, 8, game11, [0, 1, 2, 3, 4, 5, 6], proof11⟩,
  ⟨8, 7, game9, [0, 1, 2, 3, 4], proof9⟩] (by decide +kernel)

def game18 : Targets := [[0, 1, 2, 3], [3, 4, 5]]
set_option maxHeartbeats 5000000 in
theorem proof18 : Guarded game18 := Binary.certify game18 [
  ⟨0, 3, game0, [], proof0⟩,
  ⟨1, 3, game0, [], proof0⟩,
  ⟨2, 3, game0, [], proof0⟩,
  ⟨3, 0, game1, [4, 5], proof1⟩,
  ⟨4, 3, game0, [], proof0⟩,
  ⟨5, 3, game0, [], proof0⟩] (by decide +kernel)

def game19 : Targets := [[0, 1, 2], [3, 4, 5], [5, 8], [2, 6, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof19 : Guarded game19 := Binary.certify game19 [
  ⟨0, 2, game2, [3, 4, 5, 8], proof2⟩,
  ⟨1, 2, game2, [3, 4, 5, 8], proof2⟩,
  ⟨2, 5, game9, [0, 1, 6, 7, 8], proof9⟩,
  ⟨3, 5, game18, [6, 7, 8, 2, 0, 1], proof18⟩,
  ⟨4, 5, game18, [6, 7, 8, 2, 0, 1], proof18⟩,
  ⟨5, 8, game9, [3, 4, 0, 1, 2], proof9⟩,
  ⟨6, 2, game2, [3, 4, 5, 8], proof2⟩,
  ⟨7, 2, game2, [3, 4, 5, 8], proof2⟩,
  ⟨8, 5, game4, [0, 1, 2, 6, 7], proof4⟩] (by decide +kernel)

def game20 : Targets := [[0, 1, 2], [2, 3, 4, 5], [6, 7], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof20 : Guarded game20 := Binary.certify game20 [
  ⟨0, 2, game2, [5, 8, 7, 6], proof2⟩,
  ⟨1, 2, game2, [5, 8, 7, 6], proof2⟩,
  ⟨2, 5, game3, [0, 1, 6, 7], proof3⟩,
  ⟨3, 2, game2, [5, 8, 7, 6], proof2⟩,
  ⟨4, 2, game2, [5, 8, 7, 6], proof2⟩,
  ⟨5, 7, game4, [0, 1, 2, 3, 4], proof4⟩,
  ⟨6, 7, game18, [3, 4, 5, 2, 0, 1], proof18⟩,
  ⟨7, 6, game16, [0, 1, 2, 3, 4, 5, 8], proof16⟩,
  ⟨8, 5, game9, [6, 7, 0, 1, 2], proof9⟩] (by decide +kernel)

def game21 : Targets := [[0, 1, 2], [1, 3, 4], [2, 4, 5]]
set_option maxHeartbeats 5000000 in
theorem proof21 : Guarded game21 := Binary.certify game21 [
  ⟨0, 1, game5, [2, 4, 5], proof5⟩,
  ⟨1, 2, game1, [3, 4], proof1⟩,
  ⟨2, 1, game1, [4, 5], proof1⟩,
  ⟨3, 1, game5, [2, 4, 5], proof5⟩,
  ⟨4, 1, game1, [2, 5], proof1⟩,
  ⟨5, 1, game1, [2, 4], proof1⟩] (by decide +kernel)

def game22 : Targets := [[0, 1, 2], [2, 4], [1, 3, 4]]
set_option maxHeartbeats 5000000 in
theorem proof22 : Guarded game22 := Binary.certify game22 [
  ⟨0, 1, game1, [2, 4], proof1⟩,
  ⟨1, 2, game1, [3, 4], proof1⟩,
  ⟨2, 4, game1, [0, 1], proof1⟩,
  ⟨3, 1, game1, [2, 4], proof1⟩,
  ⟨4, 2, game1, [1, 3], proof1⟩] (by decide +kernel)

def game23 : Targets := [[0, 1, 2, 3], [2, 4], [3, 5]]
set_option maxHeartbeats 5000000 in
theorem proof23 : Guarded game23 := Binary.certify game23 [
  ⟨0, 2, game1, [3, 5], proof1⟩,
  ⟨1, 2, game1, [3, 5], proof1⟩,
  ⟨2, 4, game2, [0, 1, 3, 5], proof2⟩,
  ⟨3, 5, game2, [0, 1, 2, 4], proof2⟩,
  ⟨4, 2, game1, [3, 5], proof1⟩,
  ⟨5, 3, game1, [2, 4], proof1⟩] (by decide +kernel)

def game24 : Targets := [[0, 1, 2, 3], [3, 5], [2, 4, 5]]
set_option maxHeartbeats 5000000 in
theorem proof24 : Guarded game24 := Binary.certify game24 [
  ⟨0, 2, game1, [3, 5], proof1⟩,
  ⟨1, 2, game1, [3, 5], proof1⟩,
  ⟨2, 3, game1, [4, 5], proof1⟩,
  ⟨3, 5, game5, [0, 1, 2], proof5⟩,
  ⟨4, 2, game1, [3, 5], proof1⟩,
  ⟨5, 3, game1, [2, 4], proof1⟩] (by decide +kernel)

def game25 : Targets := [[0, 1, 2, 3], [1, 4], [2, 5, 6], [3, 5, 7], [4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof25 : Guarded game25 := Binary.certify game25 [
  ⟨0, 1, game21, [2, 5, 6, 3, 7, 4], proof21⟩,
  ⟨1, 4, game21, [0, 2, 3, 6, 5, 7], proof21⟩,
  ⟨2, 1, game22, [3, 7, 5, 4, 6], proof22⟩,
  ⟨3, 1, game22, [2, 6, 5, 4, 7], proof22⟩,
  ⟨4, 1, game22, [2, 5, 6, 3, 7], proof22⟩,
  ⟨5, 4, game23, [0, 1, 2, 3, 6, 7], proof23⟩,
  ⟨6, 4, game24, [0, 1, 3, 2, 7, 5], proof24⟩,
  ⟨7, 4, game24, [0, 1, 2, 3, 6, 5], proof24⟩] (by decide +kernel)

def game26 : Targets := [[0, 1, 2, 3], [1, 4, 5], [2, 6, 7], [6, 8, 9], [5, 10], [3, 8, 10], [1, 7, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof26 : Guarded game26 := Binary.certify game26 [
  ⟨0, 1, game7, [2, 7, 6, 5, 10, 9, 8, 3], proof7⟩,
  ⟨1, 10, game10, [4, 5, 0, 3, 2, 8, 9, 6, 7], proof10⟩,
  ⟨2, 10, game12, [0, 3, 1, 4, 5, 8, 9, 6, 7], proof12⟩,
  ⟨3, 10, game13, [4, 5, 1, 8, 9, 6, 0, 2, 7], proof13⟩,
  ⟨4, 1, game7, [2, 7, 6, 5, 10, 9, 8, 3], proof7⟩,
  ⟨5, 10, game15, [8, 9, 6, 0, 3, 1, 2, 4, 7], proof15⟩,
  ⟨6, 10, game17, [8, 9, 4, 5, 1, 0, 3, 2, 7], proof17⟩,
  ⟨7, 10, game19, [4, 5, 1, 8, 9, 6, 0, 3, 2], proof19⟩,
  ⟨8, 10, game20, [4, 5, 1, 0, 3, 2, 9, 6, 7], proof20⟩,
  ⟨9, 10, game20, [4, 5, 1, 0, 3, 2, 8, 6, 7], proof20⟩,
  ⟨10, 5, game25, [0, 3, 1, 2, 8, 7, 9, 6], proof25⟩] (by decide +kernel)

def game27 : Targets := [[0, 1], [2, 3, 4], [4, 5]]
set_option maxHeartbeats 5000000 in
theorem proof27 : Guarded game27 := Binary.certify game27 [
  ⟨0, 1, game2, [2, 3, 4, 5], proof2⟩,
  ⟨1, 0, game2, [2, 3, 4, 5], proof2⟩,
  ⟨2, 4, game1, [0, 1], proof1⟩,
  ⟨3, 4, game1, [0, 1], proof1⟩,
  ⟨4, 5, game3, [0, 1, 2, 3], proof3⟩,
  ⟨5, 4, game1, [0, 1], proof1⟩] (by decide +kernel)

def game28 : Targets := [[0, 1, 2], [3, 4, 5], [2, 6], [5, 7]]
set_option maxHeartbeats 5000000 in
theorem proof28 : Guarded game28 := Binary.certify game28 [
  ⟨0, 2, game2, [3, 4, 5, 7], proof2⟩,
  ⟨1, 2, game2, [3, 4, 5, 7], proof2⟩,
  ⟨2, 6, game27, [0, 1, 3, 4, 5, 7], proof27⟩,
  ⟨3, 5, game2, [0, 1, 2, 6], proof2⟩,
  ⟨4, 5, game2, [0, 1, 2, 6], proof2⟩,
  ⟨5, 7, game27, [3, 4, 0, 1, 2, 6], proof27⟩,
  ⟨6, 2, game2, [3, 4, 5, 7], proof2⟩,
  ⟨7, 5, game2, [0, 1, 2, 6], proof2⟩] (by decide +kernel)

def game29 : Targets := [[0, 1], [2, 3], [4, 5]]
set_option maxHeartbeats 5000000 in
theorem proof29 : Guarded game29 := Binary.certify game29 [
  ⟨0, 1, game3, [2, 3, 4, 5], proof3⟩,
  ⟨1, 0, game3, [2, 3, 4, 5], proof3⟩,
  ⟨2, 3, game3, [0, 1, 4, 5], proof3⟩,
  ⟨3, 2, game3, [0, 1, 4, 5], proof3⟩,
  ⟨4, 5, game3, [0, 1, 2, 3], proof3⟩,
  ⟨5, 4, game3, [0, 1, 2, 3], proof3⟩] (by decide +kernel)

def game30 : Targets := [[0, 1], [2, 3], [4, 5, 6], [6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof30 : Guarded game30 := Binary.certify game30 [
  ⟨0, 1, game27, [2, 3, 4, 5, 6, 7], proof27⟩,
  ⟨1, 0, game27, [2, 3, 4, 5, 6, 7], proof27⟩,
  ⟨2, 3, game27, [0, 1, 4, 5, 6, 7], proof27⟩,
  ⟨3, 2, game27, [0, 1, 4, 5, 6, 7], proof27⟩,
  ⟨4, 6, game3, [0, 1, 2, 3], proof3⟩,
  ⟨5, 6, game3, [0, 1, 2, 3], proof3⟩,
  ⟨6, 7, game29, [0, 1, 2, 3, 4, 5], proof29⟩,
  ⟨7, 6, game3, [0, 1, 2, 3], proof3⟩] (by decide +kernel)

def game31 : Targets := [[0, 1], [2, 3, 4], [5, 6], [4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof31 : Guarded game31 := Binary.certify game31 [
  ⟨0, 1, game6, [2, 3, 4, 5, 6, 7], proof6⟩,
  ⟨1, 0, game6, [2, 3, 4, 5, 6, 7], proof6⟩,
  ⟨2, 4, game3, [0, 1, 5, 6], proof3⟩,
  ⟨3, 4, game3, [0, 1, 5, 6], proof3⟩,
  ⟨4, 6, game3, [0, 1, 2, 3], proof3⟩,
  ⟨5, 6, game9, [0, 1, 2, 3, 4], proof9⟩,
  ⟨6, 5, game27, [0, 1, 2, 3, 4, 7], proof27⟩,
  ⟨7, 4, game3, [0, 1, 5, 6], proof3⟩] (by decide +kernel)

end Cube5.Pattern

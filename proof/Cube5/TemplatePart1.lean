import Cube5.TemplatePart0

namespace Cube5.Pattern

def game32 : Targets := [[0, 1], [2, 3, 4], [1, 4, 6], [3, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof32 : Guarded game32 := Binary.certify game32 [
  ⟨0, 1, game4, [2, 4, 3, 5, 6], proof4⟩,
  ⟨1, 0, game22, [2, 3, 4, 5, 6], proof22⟩,
  ⟨2, 1, game2, [5, 6, 3, 4], proof2⟩,
  ⟨3, 1, game3, [2, 4, 5, 6], proof3⟩,
  ⟨4, 1, game2, [5, 6, 3, 2], proof2⟩,
  ⟨5, 1, game2, [2, 4, 3, 6], proof2⟩,
  ⟨6, 1, game2, [2, 4, 3, 5], proof2⟩] (by decide +kernel)

def game33 : Targets := [[0, 1], [1, 2, 3], [4, 5, 6], [3, 6, 8], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof33 : Guarded game33 := Binary.certify game33 [
  ⟨0, 1, game21, [3, 6, 8, 4, 5, 7], proof21⟩,
  ⟨1, 0, game32, [2, 3, 4, 5, 6, 7, 8], proof32⟩,
  ⟨2, 1, game21, [3, 6, 8, 4, 5, 7], proof21⟩,
  ⟨3, 1, game22, [4, 5, 6, 7, 8], proof22⟩,
  ⟨4, 1, game22, [3, 8, 6, 7, 5], proof22⟩,
  ⟨5, 3, game29, [0, 1, 4, 6, 7, 8], proof29⟩,
  ⟨6, 3, game27, [0, 1, 7, 8, 5, 4], proof27⟩,
  ⟨7, 1, game22, [3, 6, 8, 4, 5], proof22⟩,
  ⟨8, 3, game27, [0, 1, 4, 6, 5, 7], proof27⟩] (by decide +kernel)

def game34 : Targets := [[0, 1, 2], [3, 4, 5], [5, 7], [2, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof34 : Guarded game34 := Binary.certify game34 [
  ⟨0, 2, game2, [3, 4, 5, 7], proof2⟩,
  ⟨1, 2, game2, [3, 4, 5, 7], proof2⟩,
  ⟨2, 5, game3, [0, 1, 6, 7], proof3⟩,
  ⟨3, 5, game4, [0, 1, 2, 6, 7], proof4⟩,
  ⟨4, 5, game4, [0, 1, 2, 6, 7], proof4⟩,
  ⟨5, 7, game9, [3, 4, 0, 1, 2], proof9⟩,
  ⟨6, 2, game2, [3, 4, 5, 7], proof2⟩,
  ⟨7, 5, game2, [0, 1, 2, 6], proof2⟩] (by decide +kernel)

def game35 : Targets := [[0, 1, 2], [3, 4, 5], [4, 6, 7], [2, 5, 7, 9], [1, 8, 9], [7, 10], [5, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof35 : Guarded game35 := Binary.certify game35 [
  ⟨0, 5, game28, [4, 6, 7, 8, 9, 1, 10, 2], proof28⟩,
  ⟨1, 5, game30, [0, 2, 8, 9, 4, 6, 7, 10], proof30⟩,
  ⟨2, 5, game28, [4, 6, 7, 8, 9, 1, 10, 0], proof28⟩,
  ⟨3, 5, game12, [0, 2, 1, 8, 9, 4, 6, 7, 10], proof12⟩,
  ⟨4, 7, game7, [0, 2, 1, 3, 5, 9, 8, 10], proof7⟩,
  ⟨5, 7, game31, [3, 4, 0, 2, 1, 10, 8, 9], proof31⟩,
  ⟨6, 7, game13, [0, 2, 1, 3, 4, 5, 9, 8, 10], proof13⟩,
  ⟨7, 10, game33, [6, 4, 3, 5, 0, 1, 2, 8, 9], proof33⟩,
  ⟨8, 5, game28, [0, 2, 1, 4, 6, 7, 9, 10], proof28⟩,
  ⟨9, 5, game28, [0, 2, 1, 4, 6, 7, 8, 10], proof28⟩,
  ⟨10, 7, game34, [0, 2, 1, 3, 4, 5, 9, 8], proof34⟩] (by decide +kernel)

def game36 : Targets := [[0, 1, 2], [1, 3, 4], [2, 5, 6], [4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof36 : Guarded game36 := Binary.certify game36 [
  ⟨0, 1, game4, [2, 5, 6, 4, 7], proof4⟩,
  ⟨1, 2, game2, [6, 7, 4, 3], proof2⟩,
  ⟨2, 1, game2, [4, 7, 6, 5], proof2⟩,
  ⟨3, 1, game4, [2, 5, 6, 4, 7], proof4⟩,
  ⟨4, 1, game2, [2, 5, 6, 7], proof2⟩,
  ⟨5, 1, game2, [4, 7, 6, 2], proof2⟩,
  ⟨6, 1, game3, [2, 5, 4, 7], proof3⟩,
  ⟨7, 1, game2, [2, 5, 6, 4], proof2⟩] (by decide +kernel)

def game37 : Targets := [[0, 1, 2, 3], [2, 4, 5], [3, 6, 7], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof37 : Guarded game37 := Binary.certify game37 [
  ⟨0, 2, game4, [3, 6, 7, 5, 8], proof4⟩,
  ⟨1, 2, game4, [3, 6, 7, 5, 8], proof4⟩,
  ⟨2, 3, game2, [7, 8, 5, 4], proof2⟩,
  ⟨3, 2, game2, [5, 8, 7, 6], proof2⟩,
  ⟨4, 2, game4, [3, 6, 7, 5, 8], proof4⟩,
  ⟨5, 2, game2, [3, 6, 7, 8], proof2⟩,
  ⟨6, 2, game2, [5, 8, 7, 3], proof2⟩,
  ⟨7, 2, game3, [3, 6, 5, 8], proof3⟩,
  ⟨8, 2, game2, [3, 6, 7, 5], proof2⟩] (by decide +kernel)

def game38 : Targets := [[0, 1, 2], [1, 3, 4], [4, 6], [2, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof38 : Guarded game38 := Binary.certify game38 [
  ⟨0, 1, game2, [2, 5, 6, 4], proof2⟩,
  ⟨1, 4, game2, [5, 6, 2, 0], proof2⟩,
  ⟨2, 4, game3, [0, 1, 5, 6], proof3⟩,
  ⟨3, 1, game2, [2, 5, 6, 4], proof2⟩,
  ⟨4, 6, game2, [0, 2, 1, 3], proof2⟩,
  ⟨5, 2, game2, [1, 3, 4, 6], proof2⟩,
  ⟨6, 4, game2, [0, 1, 2, 5], proof2⟩] (by decide +kernel)

def game39 : Targets := [[0, 1], [2, 3, 4], [3, 5, 6], [6, 8], [1, 4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof39 : Guarded game39 := Binary.certify game39 [
  ⟨0, 1, game6, [2, 4, 3, 8, 6, 5], proof6⟩,
  ⟨1, 0, game38, [2, 3, 4, 5, 6, 7, 8], proof38⟩,
  ⟨2, 3, game23, [4, 7, 1, 8, 0, 6], proof23⟩,
  ⟨3, 6, game23, [7, 8, 1, 4, 0, 2], proof23⟩,
  ⟨4, 6, game27, [2, 3, 7, 8, 1, 0], proof27⟩,
  ⟨5, 3, game23, [4, 7, 1, 8, 0, 6], proof23⟩,
  ⟨6, 8, game27, [0, 1, 2, 4, 3, 5], proof27⟩,
  ⟨7, 1, game6, [2, 4, 3, 8, 6, 5], proof6⟩,
  ⟨8, 6, game6, [2, 3, 4, 0, 1, 7], proof6⟩] (by decide +kernel)

def game40 : Targets := [[0, 1, 2, 3], [2, 4, 5], [3, 7], [5, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof40 : Guarded game40 := Binary.certify game40 [
  ⟨0, 2, game2, [5, 6, 7, 3], proof2⟩,
  ⟨1, 2, game2, [5, 6, 7, 3], proof2⟩,
  ⟨2, 3, game2, [6, 7, 5, 4], proof2⟩,
  ⟨3, 7, game4, [0, 1, 2, 4, 5], proof4⟩,
  ⟨4, 2, game2, [5, 6, 7, 3], proof2⟩,
  ⟨5, 3, game3, [2, 4, 6, 7], proof3⟩,
  ⟨6, 3, game2, [2, 4, 5, 7], proof2⟩,
  ⟨7, 3, game2, [2, 4, 5, 6], proof2⟩] (by decide +kernel)

def game41 : Targets := [[0, 1, 2], [1, 3, 4, 5], [4, 6, 7], [5, 7, 9], [2, 8, 9], [7, 10], [5, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof41 : Guarded game41 := Binary.certify game41 [
  ⟨0, 5, game28, [4, 6, 7, 8, 9, 2, 10, 1], proof28⟩,
  ⟨1, 5, game28, [4, 6, 7, 8, 9, 2, 10, 0], proof28⟩,
  ⟨2, 5, game30, [0, 1, 8, 9, 4, 6, 7, 10], proof30⟩,
  ⟨3, 5, game12, [0, 1, 2, 8, 9, 4, 6, 7, 10], proof12⟩,
  ⟨4, 7, game36, [0, 1, 2, 3, 5, 9, 8, 10], proof36⟩,
  ⟨5, 7, game7, [3, 4, 1, 10, 8, 0, 2, 9], proof7⟩,
  ⟨6, 7, game37, [3, 4, 1, 5, 0, 2, 10, 8, 9], proof37⟩,
  ⟨7, 10, game39, [6, 4, 0, 2, 1, 8, 9, 3, 5], proof39⟩,
  ⟨8, 5, game28, [0, 1, 2, 4, 6, 7, 9, 10], proof28⟩,
  ⟨9, 5, game28, [0, 1, 2, 4, 6, 7, 8, 10], proof28⟩,
  ⟨10, 7, game40, [3, 4, 1, 5, 0, 2, 9, 8], proof40⟩] (by decide +kernel)

def game42 : Targets := [[0, 1, 2, 3], [2, 4, 5], [3, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof42 : Guarded game42 := Binary.certify game42 [
  ⟨0, 2, game5, [3, 5, 6], proof5⟩,
  ⟨1, 2, game5, [3, 5, 6], proof5⟩,
  ⟨2, 3, game1, [4, 5], proof1⟩,
  ⟨3, 2, game1, [5, 6], proof1⟩,
  ⟨4, 2, game5, [3, 5, 6], proof5⟩,
  ⟨5, 2, game1, [3, 6], proof1⟩,
  ⟨6, 2, game1, [3, 5], proof1⟩] (by decide +kernel)

def game43 : Targets := [[0, 1, 2], [1, 3, 4, 5], [4, 6], [2, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof43 : Guarded game43 := Binary.certify game43 [
  ⟨0, 1, game2, [2, 5, 6, 4], proof2⟩,
  ⟨1, 2, game2, [3, 5, 4, 6], proof2⟩,
  ⟨2, 4, game3, [0, 1, 5, 6], proof3⟩,
  ⟨3, 1, game2, [2, 5, 6, 4], proof2⟩,
  ⟨4, 6, game4, [0, 2, 1, 3, 5], proof4⟩,
  ⟨5, 2, game2, [1, 3, 4, 6], proof2⟩,
  ⟨6, 4, game2, [0, 1, 2, 5], proof2⟩] (by decide +kernel)

def game44 : Targets := [[0, 1], [2, 3, 4], [3, 5, 6, 7], [1, 6, 8], [4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof44 : Guarded game44 := Binary.certify game44 [
  ⟨0, 1, game42, [5, 6, 3, 7, 2, 4, 8], proof42⟩,
  ⟨1, 0, game43, [2, 3, 4, 5, 6, 7, 8], proof43⟩,
  ⟨2, 1, game24, [5, 6, 7, 3, 8, 4], proof24⟩,
  ⟨3, 1, game6, [5, 6, 7, 2, 4, 8], proof6⟩,
  ⟨4, 1, game23, [5, 6, 3, 7, 2, 8], proof23⟩,
  ⟨5, 1, game21, [2, 3, 4, 6, 7, 8], proof21⟩,
  ⟨6, 1, game21, [2, 3, 4, 5, 7, 8], proof21⟩,
  ⟨7, 1, game6, [5, 6, 3, 8, 4, 2], proof6⟩,
  ⟨8, 1, game24, [5, 6, 3, 7, 2, 4], proof24⟩] (by decide +kernel)

def game45 : Targets := [[0, 1, 2, 3], [2, 4], [5, 6], [3, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof45 : Guarded game45 := Binary.certify game45 [
  ⟨0, 2, game2, [3, 7, 6, 5], proof2⟩,
  ⟨1, 2, game2, [3, 7, 6, 5], proof2⟩,
  ⟨2, 4, game6, [0, 1, 3, 5, 6, 7], proof6⟩,
  ⟨3, 6, game2, [0, 1, 2, 4], proof2⟩,
  ⟨4, 2, game2, [3, 7, 6, 5], proof2⟩,
  ⟨5, 6, game14, [0, 1, 3, 2, 4], proof14⟩,
  ⟨6, 5, game23, [0, 1, 2, 3, 4, 7], proof23⟩,
  ⟨7, 3, game3, [2, 4, 5, 6], proof3⟩] (by decide +kernel)

def game46 : Targets := [[0, 1, 2, 3], [2, 4, 5], [5, 7], [3, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof46 : Guarded game46 := Binary.certify game46 [
  ⟨0, 2, game2, [3, 6, 7, 5], proof2⟩,
  ⟨1, 2, game2, [3, 6, 7, 5], proof2⟩,
  ⟨2, 5, game4, [0, 1, 3, 6, 7], proof4⟩,
  ⟨3, 5, game9, [6, 7, 0, 1, 2], proof9⟩,
  ⟨4, 2, game2, [3, 6, 7, 5], proof2⟩,
  ⟨5, 7, game14, [0, 1, 3, 2, 4], proof14⟩,
  ⟨6, 3, game2, [2, 4, 5, 7], proof2⟩,
  ⟨7, 5, game14, [0, 1, 2, 3, 6], proof14⟩] (by decide +kernel)

def game47 : Targets := [[0, 1, 2, 3], [4, 5, 6], [1, 7, 8], [2, 5, 9], [3, 6, 8, 9], [6, 10], [7, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof47 : Guarded game47 := Binary.certify game47 [
  ⟨0, 6, game36, [3, 1, 2, 8, 7, 5, 9, 10], proof36⟩,
  ⟨1, 6, game7, [0, 3, 2, 8, 7, 5, 9, 10], proof7⟩,
  ⟨2, 6, game7, [0, 3, 1, 5, 9, 8, 7, 10], proof7⟩,
  ⟨3, 6, game36, [0, 1, 2, 8, 7, 5, 9, 10], proof36⟩,
  ⟨4, 6, game37, [0, 3, 1, 2, 8, 7, 5, 9, 10], proof37⟩,
  ⟨5, 6, game40, [0, 3, 1, 2, 8, 7, 10, 9], proof40⟩,
  ⟨6, 10, game44, [4, 5, 7, 1, 8, 0, 2, 3, 9], proof44⟩,
  ⟨7, 6, game45, [0, 3, 1, 2, 8, 10, 9, 5], proof45⟩,
  ⟨8, 6, game40, [0, 3, 2, 1, 5, 9, 10, 7], proof40⟩,
  ⟨9, 6, game45, [0, 3, 2, 1, 5, 10, 7, 8], proof45⟩,
  ⟨10, 6, game46, [0, 3, 1, 2, 8, 7, 5, 9], proof46⟩] (by decide +kernel)

def game48 : Targets := [[0, 1, 2, 3], [1, 4, 5], [2, 6, 7], [3, 5, 9], [6, 8, 9], [5, 7, 10], [3, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof48 : Guarded game48 := Binary.certify game48 [
  ⟨0, 3, game13, [1, 4, 5, 8, 9, 6, 10, 7, 2], proof13⟩,
  ⟨1, 3, game7, [8, 9, 6, 4, 5, 2, 7, 10], proof7⟩,
  ⟨2, 3, game34, [1, 4, 5, 8, 9, 6, 10, 7], proof34⟩,
  ⟨3, 5, game7, [0, 1, 2, 10, 8, 7, 6, 9], proof7⟩,
  ⟨4, 3, game7, [8, 9, 6, 1, 5, 2, 7, 10], proof7⟩,
  ⟨5, 3, game31, [1, 4, 8, 9, 6, 10, 7, 2], proof31⟩,
  ⟨6, 3, game31, [8, 9, 1, 4, 5, 2, 7, 10], proof31⟩,
  ⟨7, 3, game28, [1, 4, 5, 8, 9, 6, 10, 2], proof28⟩,
  ⟨8, 3, game7, [1, 4, 5, 9, 6, 10, 7, 2], proof7⟩,
  ⟨9, 3, game7, [1, 4, 5, 8, 6, 10, 7, 2], proof7⟩,
  ⟨10, 3, game34, [8, 9, 6, 1, 4, 5, 2, 7], proof34⟩] (by decide +kernel)

def game49 : Targets := [[0, 1, 2], [1, 3, 4], [4, 5, 6], [2, 6, 8], [4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof49 : Guarded game49 := Binary.certify game49 [
  ⟨0, 4, game2, [6, 8, 2, 1], proof2⟩,
  ⟨1, 4, game2, [6, 8, 2, 0], proof2⟩,
  ⟨2, 4, game3, [0, 1, 6, 8], proof3⟩,
  ⟨3, 4, game4, [0, 1, 2, 6, 8], proof4⟩,
  ⟨4, 2, game29, [1, 3, 5, 6, 7, 8], proof29⟩,
  ⟨5, 4, game4, [0, 1, 2, 6, 8], proof4⟩,
  ⟨6, 4, game2, [0, 1, 2, 8], proof2⟩,
  ⟨7, 4, game4, [0, 1, 2, 6, 8], proof4⟩,
  ⟨8, 4, game2, [0, 1, 2, 6], proof2⟩] (by decide +kernel)

def game50 : Targets := [[0, 1, 2], [2, 5], [3, 4, 5]]
set_option maxHeartbeats 5000000 in
theorem proof50 : Guarded game50 := Binary.certify game50 [
  ⟨0, 2, game5, [3, 4, 5], proof5⟩,
  ⟨1, 2, game5, [3, 4, 5], proof5⟩,
  ⟨2, 5, game1, [0, 1], proof1⟩,
  ⟨3, 2, game1, [4, 5], proof1⟩,
  ⟨4, 2, game1, [3, 5], proof1⟩,
  ⟨5, 2, game1, [3, 4], proof1⟩] (by decide +kernel)

def game51 : Targets := [[0, 1, 2], [3, 4, 5], [1, 4, 6, 7], [2, 5, 8], [7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof51 : Guarded game51 := Binary.certify game51 [
  ⟨0, 1, game6, [3, 4, 5, 7, 8, 2], proof6⟩,
  ⟨1, 2, game6, [3, 5, 4, 8, 7, 6], proof6⟩,
  ⟨2, 5, game23, [4, 6, 1, 7, 0, 8], proof23⟩,
  ⟨3, 2, game23, [1, 6, 4, 7, 5, 8], proof23⟩,
  ⟨4, 2, game27, [3, 5, 1, 6, 7, 8], proof27⟩,
  ⟨5, 2, game23, [1, 6, 4, 7, 3, 8], proof23⟩,
  ⟨6, 1, game6, [3, 4, 5, 7, 8, 2], proof6⟩,
  ⟨7, 8, game8, [0, 2, 1, 3, 5, 4, 6], proof8⟩,
  ⟨8, 7, game50, [0, 1, 2, 3, 4, 5], proof50⟩] (by decide +kernel)

def game52 : Targets := [[0, 1, 2, 3], [1, 4, 5], [5, 6, 7], [3, 5, 8], [2, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof52 : Guarded game52 := Binary.certify game52 [
  ⟨0, 5, game4, [1, 3, 2, 7, 8], proof4⟩,
  ⟨1, 5, game4, [0, 3, 2, 7, 8], proof4⟩,
  ⟨2, 5, game9, [7, 8, 0, 1, 3], proof9⟩,
  ⟨3, 5, game4, [0, 1, 2, 7, 8], proof4⟩,
  ⟨4, 5, game18, [0, 1, 3, 2, 7, 8], proof18⟩,
  ⟨5, 2, game29, [1, 4, 3, 8, 6, 7], proof29⟩,
  ⟨6, 5, game18, [0, 1, 3, 2, 7, 8], proof18⟩,
  ⟨7, 5, game14, [0, 1, 3, 2, 8], proof14⟩,
  ⟨8, 5, game14, [0, 1, 3, 2, 7], proof14⟩] (by decide +kernel)

def game53 : Targets := [[0, 1], [2, 3, 4], [4, 7], [5, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof53 : Guarded game53 := Binary.certify game53 [
  ⟨0, 1, game50, [2, 3, 4, 5, 6, 7], proof50⟩,
  ⟨1, 0, game50, [2, 3, 4, 5, 6, 7], proof50⟩,
  ⟨2, 4, game9, [0, 1, 5, 6, 7], proof9⟩,
  ⟨3, 4, game9, [0, 1, 5, 6, 7], proof9⟩,
  ⟨4, 7, game3, [0, 1, 2, 3], proof3⟩,
  ⟨5, 4, game3, [0, 1, 6, 7], proof3⟩,
  ⟨6, 4, game3, [0, 1, 5, 7], proof3⟩,
  ⟨7, 4, game3, [0, 1, 5, 6], proof3⟩] (by decide +kernel)

def game54 : Targets := [[0, 1, 2, 3], [1, 4, 5], [6, 7], [3, 5, 7, 9], [2, 8, 9], [3, 6, 10], [5, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof54 : Guarded game54 := Binary.certify game54 [
  ⟨0, 3, game10, [6, 7, 1, 4, 5, 2, 9, 8, 10], proof10⟩,
  ⟨1, 3, game31, [6, 7, 2, 9, 8, 4, 5, 10], proof31⟩,
  ⟨2, 3, game31, [6, 7, 1, 4, 5, 9, 8, 10], proof31⟩,
  ⟨3, 6, game49, [0, 1, 2, 4, 5, 7, 9, 10, 8], proof49⟩,
  ⟨4, 3, game31, [6, 7, 2, 9, 8, 1, 5, 10], proof31⟩,
  ⟨5, 3, game30, [1, 4, 6, 7, 2, 9, 8, 10], proof30⟩,
  ⟨6, 7, game51, [4, 1, 5, 9, 2, 8, 0, 3, 10], proof51⟩,
  ⟨7, 6, game52, [0, 1, 2, 3, 4, 5, 10, 8, 9], proof52⟩,
  ⟨8, 3, game30, [2, 9, 6, 7, 1, 4, 5, 10], proof30⟩,
  ⟨9, 3, game31, [6, 7, 1, 4, 5, 2, 8, 10], proof31⟩,
  ⟨10, 3, game53, [6, 7, 1, 4, 5, 2, 9, 8], proof53⟩] (by decide +kernel)

def game55 : Targets := [[0, 1], [2, 3, 4], [4, 6], [1, 3, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof55 : Guarded game55 := Binary.certify game55 [
  ⟨0, 1, game2, [2, 3, 4, 6], proof2⟩,
  ⟨1, 0, game22, [2, 3, 4, 5, 6], proof22⟩,
  ⟨2, 3, game3, [0, 1, 4, 6], proof3⟩,
  ⟨3, 4, game2, [5, 6, 1, 0], proof2⟩,
  ⟨4, 6, game3, [0, 1, 2, 3], proof3⟩,
  ⟨5, 1, game2, [2, 3, 4, 6], proof2⟩,
  ⟨6, 4, game2, [3, 5, 1, 0], proof2⟩] (by decide +kernel)

def game56 : Targets := [[0, 1, 2], [3, 4, 5], [1, 4, 6], [2, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof56 : Guarded game56 := Binary.certify game56 [
  ⟨0, 1, game4, [2, 6, 5, 3, 4], proof4⟩,
  ⟨1, 2, game2, [3, 5, 4, 6], proof2⟩,
  ⟨2, 1, game2, [3, 4, 5, 6], proof2⟩,
  ⟨3, 1, game2, [2, 6, 5, 4], proof2⟩,
  ⟨4, 1, game2, [2, 6, 5, 3], proof2⟩,
  ⟨5, 1, game3, [2, 6, 3, 4], proof3⟩,
  ⟨6, 1, game2, [3, 4, 5, 2], proof2⟩] (by decide +kernel)

def game57 : Targets := [[0, 1, 2], [2, 5], [3, 4, 5], [2, 4, 6]]
set_option maxHeartbeats 5000000 in
theorem proof57 : Guarded game57 := Binary.certify game57 [
  ⟨0, 2, game5, [3, 4, 5], proof5⟩,
  ⟨1, 2, game5, [3, 4, 5], proof5⟩,
  ⟨2, 5, game3, [0, 1, 4, 6], proof3⟩,
  ⟨3, 2, game1, [4, 5], proof1⟩,
  ⟨4, 2, game1, [3, 5], proof1⟩,
  ⟨5, 2, game1, [3, 4], proof1⟩,
  ⟨6, 2, game5, [3, 4, 5], proof5⟩] (by decide +kernel)

def game58 : Targets := [[0, 1, 2], [3, 4], [2, 4, 6], [5, 6, 7], [1, 3, 5, 8], [2, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof58 : Guarded game58 := Binary.certify game58 [
  ⟨0, 2, game16, [6, 7, 5, 1, 8, 3, 4], proof16⟩,
  ⟨1, 2, game6, [6, 7, 5, 4, 3, 8], proof6⟩,
  ⟨2, 4, game55, [0, 1, 6, 5, 7, 3, 8], proof55⟩,
  ⟨3, 4, game56, [0, 1, 2, 6, 5, 7, 8], proof56⟩,
  ⟨4, 3, game57, [0, 1, 2, 5, 7, 6, 8], proof57⟩,
  ⟨5, 2, game27, [6, 7, 1, 8, 3, 4], proof27⟩,
  ⟨6, 2, game23, [1, 8, 3, 5, 4, 7], proof23⟩,
  ⟨7, 2, game23, [1, 8, 3, 5, 4, 6], proof23⟩,
  ⟨8, 2, game6, [6, 7, 5, 4, 3, 1], proof6⟩] (by decide +kernel)

def game59 : Targets := [[0, 1], [1, 2, 3], [4, 5, 6], [6, 8], [3, 5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof59 : Guarded game59 := Binary.certify game59 [
  ⟨0, 1, game24, [3, 7, 5, 8, 4, 6], proof24⟩,
  ⟨1, 0, game55, [2, 3, 4, 5, 6, 7, 8], proof55⟩,
  ⟨2, 1, game24, [3, 7, 5, 8, 4, 6], proof24⟩,
  ⟨3, 1, game22, [4, 5, 6, 7, 8], proof22⟩,
  ⟨4, 5, game27, [6, 8, 2, 3, 1, 0], proof27⟩,
  ⟨5, 6, game6, [7, 8, 3, 0, 1, 2], proof6⟩,
  ⟨6, 8, game27, [4, 5, 2, 3, 1, 0], proof27⟩,
  ⟨7, 1, game22, [3, 5, 8, 4, 6], proof22⟩,
  ⟨8, 6, game6, [5, 7, 3, 0, 1, 2], proof6⟩] (by decide +kernel)

def game60 : Targets := [[0, 1], [2, 3, 4], [1, 5, 6, 7], [3, 6, 8], [4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof60 : Guarded game60 := Binary.certify game60 [
  ⟨0, 1, game21, [2, 3, 4, 6, 8, 7], proof21⟩,
  ⟨1, 0, game56, [2, 3, 4, 5, 6, 7, 8], proof56⟩,
  ⟨2, 1, game22, [6, 8, 3, 7, 4], proof22⟩,
  ⟨3, 4, game23, [5, 7, 1, 6, 0, 8], proof23⟩,
  ⟨4, 3, game23, [5, 6, 1, 7, 0, 8], proof23⟩,
  ⟨5, 1, game21, [2, 3, 4, 6, 8, 7], proof21⟩,
  ⟨6, 1, game22, [2, 4, 3, 7, 8], proof22⟩,
  ⟨7, 1, game22, [2, 3, 4, 6, 8], proof22⟩,
  ⟨8, 3, game23, [5, 6, 1, 7, 0, 4], proof23⟩] (by decide +kernel)

def game61 : Targets := [[0, 1, 2, 3], [2, 4], [3, 7], [5, 6, 7], [3, 6, 8]]
set_option maxHeartbeats 5000000 in
theorem proof61 : Guarded game61 := Binary.certify game61 [
  ⟨0, 3, game9, [2, 4, 5, 6, 7], proof9⟩,
  ⟨1, 3, game9, [2, 4, 5, 6, 7], proof9⟩,
  ⟨2, 4, game57, [0, 1, 3, 5, 6, 7, 8], proof57⟩,
  ⟨3, 7, game27, [6, 8, 0, 1, 2, 4], proof27⟩,
  ⟨4, 2, game22, [5, 6, 7, 8, 3], proof22⟩,
  ⟨5, 3, game3, [2, 4, 6, 7], proof3⟩,
  ⟨6, 3, game3, [2, 4, 5, 7], proof3⟩,
  ⟨7, 3, game3, [2, 4, 5, 6], proof3⟩,
  ⟨8, 3, game9, [2, 4, 5, 6, 7], proof9⟩] (by decide +kernel)

def game62 : Targets := [[0, 1], [2, 3, 4, 5], [4, 6], [5, 7]]
set_option maxHeartbeats 5000000 in
theorem proof62 : Guarded game62 := Binary.certify game62 [
  ⟨0, 1, game23, [2, 3, 4, 5, 6, 7], proof23⟩,
  ⟨1, 0, game23, [2, 3, 4, 5, 6, 7], proof23⟩,
  ⟨2, 4, game3, [0, 1, 5, 7], proof3⟩,
  ⟨3, 4, game3, [0, 1, 5, 7], proof3⟩,
  ⟨4, 6, game27, [0, 1, 2, 3, 5, 7], proof27⟩,
  ⟨5, 7, game27, [0, 1, 2, 3, 4, 6], proof27⟩,
  ⟨6, 4, game3, [0, 1, 5, 7], proof3⟩,
  ⟨7, 5, game3, [0, 1, 4, 6], proof3⟩] (by decide +kernel)

def game63 : Targets := [[0, 1], [1, 2, 3, 4], [5, 6], [4, 6, 8], [7, 8, 9], [3, 5, 7, 10], [4, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof63 : Guarded game63 := Binary.certify game63 [
  ⟨0, 1, game25, [3, 5, 7, 10, 6, 9, 8, 4], proof25⟩,
  ⟨1, 0, game58, [2, 3, 4, 5, 6, 7, 8, 9, 10], proof58⟩,
  ⟨2, 4, game17, [0, 1, 8, 9, 7, 3, 10, 5, 6], proof17⟩,
  ⟨3, 4, game31, [0, 1, 8, 9, 7, 6, 5, 10], proof31⟩,
  ⟨4, 6, game59, [0, 1, 2, 3, 8, 7, 9, 5, 10], proof59⟩,
  ⟨5, 6, game60, [0, 1, 8, 7, 9, 2, 3, 4, 10], proof60⟩,
  ⟨6, 5, game61, [2, 3, 1, 4, 0, 7, 9, 8, 10], proof61⟩,
  ⟨7, 4, game30, [0, 1, 8, 9, 3, 10, 5, 6], proof30⟩,
  ⟨8, 4, game62, [0, 1, 3, 10, 5, 7, 6, 9], proof62⟩,
  ⟨9, 4, game62, [0, 1, 3, 10, 5, 7, 6, 8], proof62⟩,
  ⟨10, 4, game31, [0, 1, 8, 9, 7, 6, 5, 3], proof31⟩] (by decide +kernel)

end Cube5.Pattern

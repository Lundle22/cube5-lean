import Cube5.TemplatePart5

namespace Cube5.Pattern

def game192 : Targets := [[0, 1, 2, 3], [3, 6], [1, 4, 5, 6], [2, 5, 7], [5, 8]]
set_option maxHeartbeats 5000000 in
theorem proof192 : Guarded game192 := Binary.certify game192 [
  ⟨0, 5, game2, [1, 2, 3, 6], proof2⟩,
  ⟨1, 5, game2, [0, 2, 3, 6], proof2⟩,
  ⟨2, 5, game2, [0, 1, 3, 6], proof2⟩,
  ⟨3, 6, game6, [0, 1, 2, 8, 5, 7], proof6⟩,
  ⟨4, 5, game14, [0, 1, 2, 3, 6], proof14⟩,
  ⟨5, 8, game55, [7, 2, 4, 1, 6, 0, 3], proof55⟩,
  ⟨6, 3, game74, [1, 4, 5, 2, 7, 8], proof74⟩,
  ⟨7, 5, game14, [0, 1, 2, 3, 6], proof14⟩,
  ⟨8, 5, game14, [0, 1, 2, 3, 6], proof14⟩] (by decide +kernel)

def game193 : Targets := [[0, 1, 2, 3], [3, 5], [1, 4, 5, 6], [2, 6, 8], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof193 : Guarded game193 := Binary.certify game193 [
  ⟨0, 5, game4, [1, 3, 2, 6, 8], proof4⟩,
  ⟨1, 5, game4, [0, 3, 2, 6, 8], proof4⟩,
  ⟨2, 5, game9, [6, 8, 0, 1, 3], proof9⟩,
  ⟨3, 5, game4, [0, 1, 2, 6, 8], proof4⟩,
  ⟨4, 5, game18, [0, 1, 3, 2, 6, 8], proof18⟩,
  ⟨5, 3, game6, [1, 4, 6, 7, 8, 2], proof6⟩,
  ⟨6, 5, game14, [0, 1, 3, 2, 8], proof14⟩,
  ⟨7, 5, game18, [0, 1, 3, 2, 6, 8], proof18⟩,
  ⟨8, 5, game14, [0, 1, 3, 2, 6], proof14⟩] (by decide +kernel)

def game194 : Targets := [[0, 1, 2, 3], [3, 6], [0, 4, 5, 6], [1, 7, 8], [4, 7, 9], [2, 5, 8, 9], [6, 8, 10], [3, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof194 : Guarded game194 := Binary.certify game194 [
  ⟨0, 3, game190, [2, 8, 5, 9, 10, 6, 1, 7, 4], proof190⟩,
  ⟨1, 3, game191, [0, 5, 6, 4, 2, 8, 9, 10, 7], proof191⟩,
  ⟨2, 3, game52, [0, 6, 4, 5, 10, 8, 1, 7, 9], proof52⟩,
  ⟨3, 6, game152, [0, 2, 1, 5, 9, 8, 4, 7, 10], proof152⟩,
  ⟨4, 3, game150, [0, 5, 6, 2, 8, 9, 10, 1, 7], proof150⟩,
  ⟨5, 3, game49, [0, 6, 4, 10, 8, 1, 7, 2, 9], proof49⟩,
  ⟨6, 3, game152, [0, 5, 4, 2, 8, 9, 1, 7, 10], proof152⟩,
  ⟨7, 3, game192, [0, 5, 6, 4, 2, 8, 9, 10, 1], proof192⟩,
  ⟨8, 3, game155, [10, 6, 1, 7, 2, 5, 9, 0, 4], proof155⟩,
  ⟨9, 3, game114, [0, 5, 6, 4, 2, 8, 10, 1, 7], proof114⟩,
  ⟨10, 3, game193, [0, 5, 4, 6, 2, 8, 9, 1, 7], proof193⟩] (by decide +kernel)

def game195 : Targets := [[0, 1], [2, 3, 4], [3, 5, 6, 7], [6, 8], [1, 4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof195 : Guarded game195 := Binary.certify game195 [
  ⟨0, 1, game16, [2, 4, 3, 5, 7, 6, 8], proof16⟩,
  ⟨1, 0, game43, [2, 3, 4, 5, 6, 7, 8], proof43⟩,
  ⟨2, 1, game23, [5, 7, 3, 6, 4, 8], proof23⟩,
  ⟨3, 1, game27, [2, 4, 5, 7, 6, 8], proof27⟩,
  ⟨4, 1, game23, [5, 7, 3, 6, 2, 8], proof23⟩,
  ⟨5, 1, game6, [2, 4, 3, 8, 6, 7], proof6⟩,
  ⟨6, 8, game11, [0, 1, 2, 4, 3, 5, 7], proof11⟩,
  ⟨7, 1, game6, [2, 4, 3, 8, 6, 5], proof6⟩,
  ⟨8, 6, game6, [2, 3, 4, 0, 1, 7], proof6⟩] (by decide +kernel)

def game196 : Targets := [[0, 1, 2], [3, 4, 5, 6], [3, 7, 8], [2, 6, 9], [1, 4, 7, 9], [2, 3, 10], [1, 5, 10], [8, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof196 : Guarded game196 := Binary.certify game196 [
  ⟨0, 1, game171, [4, 5, 3, 6, 7, 8, 9, 2, 10], proof171⟩,
  ⟨1, 2, game25, [6, 5, 3, 4, 10, 7, 8, 9], proof25⟩,
  ⟨2, 10, game195, [0, 1, 8, 3, 7, 5, 6, 4, 9], proof195⟩,
  ⟨3, 2, game78, [6, 5, 4, 8, 7, 10, 1, 9], proof78⟩,
  ⟨4, 1, game138, [5, 3, 6, 7, 8, 9, 2, 10], proof138⟩,
  ⟨5, 1, game138, [4, 3, 6, 7, 8, 9, 2, 10], proof138⟩,
  ⟨6, 1, game75, [4, 5, 3, 7, 8, 9, 2, 10], proof75⟩,
  ⟨7, 1, game132, [4, 5, 6, 3, 9, 2, 10, 8], proof132⟩,
  ⟨8, 2, game80, [6, 3, 5, 4, 7, 10, 9, 1], proof80⟩,
  ⟨9, 2, game81, [6, 3, 5, 4, 8, 10, 7, 1], proof81⟩,
  ⟨10, 2, game80, [6, 5, 3, 4, 1, 8, 9, 7], proof80⟩] (by decide +kernel)

def game197 : Targets := [[0, 1, 2], [3, 4], [5, 6, 7], [2, 6, 8], [4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof197 : Guarded game197 := Binary.certify game197 [
  ⟨0, 2, game6, [5, 6, 7, 3, 4, 8], proof6⟩,
  ⟨1, 2, game6, [5, 6, 7, 3, 4, 8], proof6⟩,
  ⟨2, 4, game27, [0, 1, 5, 7, 6, 8], proof27⟩,
  ⟨3, 4, game8, [0, 1, 2, 5, 7, 6, 8], proof8⟩,
  ⟨4, 3, game90, [0, 1, 2, 5, 7, 6, 8], proof90⟩,
  ⟨5, 4, game6, [0, 1, 2, 7, 6, 8], proof6⟩,
  ⟨6, 4, game27, [5, 7, 0, 1, 2, 8], proof27⟩,
  ⟨7, 4, game6, [0, 1, 2, 5, 6, 8], proof6⟩,
  ⟨8, 4, game50, [0, 1, 2, 5, 7, 6], proof50⟩] (by decide +kernel)

def game198 : Targets := [[0, 1, 2, 3], [3, 5], [2, 4, 5, 6], [6, 8], [2, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof198 : Guarded game198 := Binary.certify game198 [
  ⟨0, 2, game3, [3, 5, 6, 8], proof3⟩,
  ⟨1, 2, game3, [3, 5, 6, 8], proof3⟩,
  ⟨2, 6, game27, [7, 8, 0, 1, 3, 5], proof27⟩,
  ⟨3, 5, game6, [0, 1, 2, 6, 8, 7], proof6⟩,
  ⟨4, 2, game3, [3, 5, 6, 8], proof3⟩,
  ⟨5, 3, game22, [4, 2, 6, 7, 8], proof22⟩,
  ⟨6, 8, game24, [0, 1, 2, 3, 4, 5], proof24⟩,
  ⟨7, 2, game3, [3, 5, 6, 8], proof3⟩,
  ⟨8, 6, game23, [0, 1, 2, 3, 7, 5], proof23⟩] (by decide +kernel)

def game199 : Targets := [[0, 1, 2], [2, 3, 4], [2, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof199 : Guarded game199 := Binary.certify game199 [
  ⟨0, 2, game0, [], proof0⟩,
  ⟨1, 2, game0, [], proof0⟩,
  ⟨2, 0, game3, [3, 4, 5, 6], proof3⟩,
  ⟨3, 2, game0, [], proof0⟩,
  ⟨4, 2, game0, [], proof0⟩,
  ⟨5, 2, game0, [], proof0⟩,
  ⟨6, 2, game0, [], proof0⟩] (by decide +kernel)

def game200 : Targets := [[0, 1, 2, 3], [2, 4, 5], [2, 6, 7], [3, 8], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof200 : Guarded game200 := Binary.certify game200 [
  ⟨0, 2, game2, [5, 7, 8, 3], proof2⟩,
  ⟨1, 2, game2, [5, 7, 8, 3], proof2⟩,
  ⟨2, 5, game27, [6, 7, 0, 1, 3, 8], proof27⟩,
  ⟨3, 8, game199, [0, 1, 2, 4, 5, 6, 7], proof199⟩,
  ⟨4, 2, game2, [5, 7, 8, 3], proof2⟩,
  ⟨5, 7, game23, [0, 1, 2, 3, 4, 8], proof23⟩,
  ⟨6, 2, game2, [5, 7, 8, 3], proof2⟩,
  ⟨7, 5, game23, [0, 1, 2, 3, 6, 8], proof23⟩,
  ⟨8, 3, game22, [4, 2, 5, 6, 7], proof22⟩] (by decide +kernel)

def game201 : Targets := [[0, 1, 2, 3], [3, 4, 5], [3, 6]]
set_option maxHeartbeats 5000000 in
theorem proof201 : Guarded game201 := Binary.certify game201 [
  ⟨0, 3, game0, [], proof0⟩,
  ⟨1, 3, game0, [], proof0⟩,
  ⟨2, 3, game0, [], proof0⟩,
  ⟨3, 6, game9, [4, 5, 0, 1, 2], proof9⟩,
  ⟨4, 3, game0, [], proof0⟩,
  ⟨5, 3, game0, [], proof0⟩,
  ⟨6, 3, game0, [], proof0⟩] (by decide +kernel)

def game202 : Targets := [[0, 1, 2, 3], [2, 4, 5], [2, 6, 7], [5, 8], [3, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof202 : Guarded game202 := Binary.certify game202 [
  ⟨0, 2, game2, [3, 7, 8, 5], proof2⟩,
  ⟨1, 2, game2, [3, 7, 8, 5], proof2⟩,
  ⟨2, 5, game6, [0, 1, 3, 6, 7, 8], proof6⟩,
  ⟨3, 5, game6, [0, 1, 2, 8, 7, 6], proof6⟩,
  ⟨4, 2, game2, [3, 7, 8, 5], proof2⟩,
  ⟨5, 8, game201, [0, 1, 3, 2, 6, 7, 4], proof201⟩,
  ⟨6, 2, game2, [3, 7, 8, 5], proof2⟩,
  ⟨7, 5, game23, [0, 1, 2, 3, 6, 8], proof23⟩,
  ⟨8, 5, game24, [0, 1, 2, 3, 6, 7], proof24⟩] (by decide +kernel)

def game203 : Targets := [[0, 1, 2, 3], [2, 4, 5, 6], [2, 7], [5, 8], [3, 6, 8]]
set_option maxHeartbeats 5000000 in
theorem proof203 : Guarded game203 := Binary.certify game203 [
  ⟨0, 2, game2, [3, 6, 8, 5], proof2⟩,
  ⟨1, 2, game2, [3, 6, 8, 5], proof2⟩,
  ⟨2, 7, game90, [0, 1, 3, 4, 5, 6, 8], proof90⟩,
  ⟨3, 5, game27, [6, 8, 0, 1, 2, 7], proof27⟩,
  ⟨4, 2, game2, [3, 6, 8, 5], proof2⟩,
  ⟨5, 8, game201, [0, 1, 3, 2, 4, 6, 7], proof201⟩,
  ⟨6, 5, game23, [0, 1, 2, 3, 7, 8], proof23⟩,
  ⟨7, 2, game2, [3, 6, 8, 5], proof2⟩,
  ⟨8, 5, game23, [0, 1, 2, 3, 7, 6], proof23⟩] (by decide +kernel)

def game204 : Targets := [[0, 1, 2, 3], [2, 4, 5, 6], [3, 5, 7], [2, 8], [6, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof204 : Guarded game204 := Binary.certify game204 [
  ⟨0, 2, game4, [3, 5, 7, 6, 8], proof4⟩,
  ⟨1, 2, game4, [3, 5, 7, 6, 8], proof4⟩,
  ⟨2, 8, game8, [0, 1, 3, 4, 6, 5, 7], proof8⟩,
  ⟨3, 2, game2, [6, 8, 7, 5], proof2⟩,
  ⟨4, 2, game4, [3, 5, 7, 6, 8], proof4⟩,
  ⟨5, 2, game2, [6, 8, 7, 3], proof2⟩,
  ⟨6, 2, game2, [3, 5, 7, 8], proof2⟩,
  ⟨7, 2, game3, [3, 5, 6, 8], proof3⟩,
  ⟨8, 2, game2, [3, 5, 7, 6], proof2⟩] (by decide +kernel)

def game205 : Targets := [[0, 1, 2, 3], [1, 4, 5], [2, 6, 7], [3, 5, 6, 8], [7, 9], [4, 8, 9], [5, 7, 10], [3, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof205 : Guarded game205 := Binary.certify game205 [
  ⟨0, 3, game98, [2, 6, 7, 1, 4, 5, 8, 9, 10], proof98⟩,
  ⟨1, 5, game98, [4, 8, 9, 0, 2, 3, 6, 7, 10], proof98⟩,
  ⟨2, 7, game190, [6, 3, 5, 8, 0, 1, 10, 9, 4], proof190⟩,
  ⟨3, 7, game197, [0, 2, 1, 10, 9, 6, 5, 8, 4], proof197⟩,
  ⟨4, 7, game198, [0, 2, 3, 1, 6, 5, 8, 10, 9], proof198⟩,
  ⟨5, 7, game200, [0, 2, 3, 1, 6, 8, 10, 9, 4], proof200⟩,
  ⟨6, 7, game171, [0, 2, 3, 1, 10, 9, 4, 5, 8], proof171⟩,
  ⟨7, 9, game192, [0, 3, 1, 2, 8, 5, 6, 4, 10], proof192⟩,
  ⟨8, 7, game202, [0, 2, 3, 1, 10, 9, 6, 5, 4], proof202⟩,
  ⟨9, 7, game203, [0, 2, 3, 1, 6, 8, 5, 10, 4], proof203⟩,
  ⟨10, 7, game204, [0, 2, 3, 1, 6, 5, 8, 4, 9], proof204⟩] (by decide +kernel)

def game206 : Targets := [[0, 1], [2, 3, 4], [4, 6], [3, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof206 : Guarded game206 := Binary.certify game206 [
  ⟨0, 1, game22, [2, 3, 4, 5, 6], proof22⟩,
  ⟨1, 0, game22, [2, 3, 4, 5, 6], proof22⟩,
  ⟨2, 3, game3, [0, 1, 4, 6], proof3⟩,
  ⟨3, 4, game3, [0, 1, 5, 6], proof3⟩,
  ⟨4, 6, game3, [0, 1, 2, 3], proof3⟩,
  ⟨5, 3, game3, [0, 1, 4, 6], proof3⟩,
  ⟨6, 4, game3, [0, 1, 3, 5], proof3⟩] (by decide +kernel)

def game207 : Targets := [[0, 1, 2], [3, 4, 5], [5, 7], [2, 4, 6, 7], [2, 8]]
set_option maxHeartbeats 5000000 in
theorem proof207 : Guarded game207 := Binary.certify game207 [
  ⟨0, 2, game2, [3, 4, 5, 7], proof2⟩,
  ⟨1, 2, game2, [3, 4, 5, 7], proof2⟩,
  ⟨2, 8, game206, [0, 1, 3, 4, 5, 6, 7], proof206⟩,
  ⟨3, 4, game27, [5, 7, 0, 1, 2, 8], proof27⟩,
  ⟨4, 5, game74, [0, 1, 2, 6, 7, 8], proof74⟩,
  ⟨5, 7, game27, [3, 4, 0, 1, 2, 8], proof27⟩,
  ⟨6, 2, game2, [3, 4, 5, 7], proof2⟩,
  ⟨7, 5, game74, [0, 1, 2, 4, 6, 8], proof74⟩,
  ⟨8, 2, game2, [3, 4, 5, 7], proof2⟩] (by decide +kernel)

def game208 : Targets := [[0, 1], [0, 2, 3], [1, 4, 5], [2, 6, 7], [4, 6, 8], [3, 5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof208 : Guarded game208 := Binary.certify game208 [
  ⟨0, 1, game43, [4, 8, 6, 5, 3, 7, 2], proof43⟩,
  ⟨1, 0, game43, [2, 7, 6, 3, 5, 8, 4], proof43⟩,
  ⟨2, 0, game43, [1, 5, 4, 3, 7, 8, 6], proof43⟩,
  ⟨3, 0, game56, [1, 4, 5, 2, 6, 7, 8], proof56⟩,
  ⟨4, 0, game55, [1, 5, 2, 7, 6, 3, 8], proof55⟩,
  ⟨5, 0, game32, [1, 4, 2, 7, 6, 3, 8], proof32⟩,
  ⟨6, 0, game55, [2, 7, 1, 5, 4, 3, 8], proof55⟩,
  ⟨7, 0, game32, [2, 6, 1, 5, 4, 3, 8], proof32⟩,
  ⟨8, 0, game38, [3, 5, 7, 1, 4, 2, 6], proof38⟩] (by decide +kernel)

def game209 : Targets := [[0, 1, 2], [3, 4, 5], [2, 5, 7], [4, 6, 7], [2, 8]]
set_option maxHeartbeats 5000000 in
theorem proof209 : Guarded game209 := Binary.certify game209 [
  ⟨0, 2, game4, [3, 5, 4, 6, 7], proof4⟩,
  ⟨1, 2, game4, [3, 5, 4, 6, 7], proof4⟩,
  ⟨2, 8, game206, [0, 1, 3, 4, 5, 6, 7], proof206⟩,
  ⟨3, 2, game2, [6, 7, 4, 5], proof2⟩,
  ⟨4, 2, game3, [3, 5, 6, 7], proof3⟩,
  ⟨5, 2, game2, [6, 7, 4, 3], proof2⟩,
  ⟨6, 2, game2, [3, 5, 4, 7], proof2⟩,
  ⟨7, 2, game2, [3, 5, 4, 6], proof2⟩,
  ⟨8, 2, game4, [3, 5, 4, 6, 7], proof4⟩] (by decide +kernel)

def game210 : Targets := [[0, 1, 2, 3], [4, 5], [2, 4, 6], [3, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof210 : Guarded game210 := Binary.certify game210 [
  ⟨0, 2, game2, [3, 6, 5, 4], proof2⟩,
  ⟨1, 2, game2, [3, 6, 5, 4], proof2⟩,
  ⟨2, 4, game4, [0, 1, 3, 5, 6], proof4⟩,
  ⟨3, 4, game9, [5, 6, 0, 1, 2], proof9⟩,
  ⟨4, 5, game14, [0, 1, 3, 2, 6], proof14⟩,
  ⟨5, 4, game14, [0, 1, 2, 3, 6], proof14⟩,
  ⟨6, 4, game14, [0, 1, 2, 3, 5], proof14⟩] (by decide +kernel)

def game211 : Targets := [[0, 1], [0, 2, 3], [2, 4, 5], [4, 6, 7], [5, 6, 8], [1, 3, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof211 : Guarded game211 := Binary.certify game211 [
  ⟨0, 1, game32, [3, 2, 7, 6, 4, 8, 5], proof32⟩,
  ⟨1, 0, game56, [2, 4, 5, 3, 7, 8, 6], proof56⟩,
  ⟨2, 0, game210, [1, 3, 7, 8, 4, 5, 6], proof210⟩,
  ⟨3, 0, game56, [1, 7, 8, 2, 4, 5, 6], proof56⟩,
  ⟨4, 2, game55, [0, 1, 5, 8, 6, 3, 7], proof55⟩,
  ⟨5, 2, game55, [0, 1, 4, 7, 6, 3, 8], proof55⟩,
  ⟨6, 4, game55, [5, 8, 2, 3, 0, 7, 1], proof55⟩,
  ⟨7, 0, game90, [1, 3, 8, 2, 4, 5, 6], proof90⟩,
  ⟨8, 0, game90, [1, 3, 7, 2, 5, 4, 6], proof90⟩] (by decide +kernel)

def game212 : Targets := [[0, 1, 2], [0, 3, 4, 5], [1, 6, 7], [4, 6, 8], [2, 5, 7, 9], [3, 8, 9], [4, 7, 10], [9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof212 : Guarded game212 := Binary.certify game212 [
  ⟨0, 4, game207, [3, 8, 9, 6, 7, 1, 5, 2, 10], proof207⟩,
  ⟨1, 7, game155, [2, 0, 10, 9, 6, 4, 8, 5, 3], proof155⟩,
  ⟨2, 7, game155, [1, 0, 10, 9, 6, 4, 8, 5, 3], proof155⟩,
  ⟨3, 9, game49, [2, 0, 1, 5, 4, 8, 6, 10, 7], proof49⟩,
  ⟨4, 10, game208, [6, 8, 1, 7, 3, 9, 0, 2, 5], proof208⟩,
  ⟨5, 4, game209, [3, 8, 9, 0, 1, 2, 6, 7, 10], proof209⟩,
  ⟨6, 4, game207, [3, 8, 9, 0, 2, 1, 5, 7, 10], proof207⟩,
  ⟨7, 10, game208, [1, 6, 2, 0, 8, 4, 9, 5, 3], proof208⟩,
  ⟨8, 9, game124, [3, 5, 0, 4, 2, 1, 10, 7, 6], proof124⟩,
  ⟨9, 10, game211, [8, 3, 6, 4, 1, 7, 2, 0, 5], proof211⟩,
  ⟨10, 9, game124, [3, 5, 0, 4, 2, 1, 8, 6, 7], proof124⟩] (by decide +kernel)

def game213 : Targets := [[0, 1, 2], [3, 4, 5], [5, 7], [2, 4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof213 : Guarded game213 := Binary.certify game213 [
  ⟨0, 2, game2, [3, 4, 5, 7], proof2⟩,
  ⟨1, 2, game2, [3, 4, 5, 7], proof2⟩,
  ⟨2, 4, game3, [0, 1, 5, 7], proof3⟩,
  ⟨3, 4, game9, [5, 7, 0, 1, 2], proof9⟩,
  ⟨4, 5, game4, [0, 1, 2, 6, 7], proof4⟩,
  ⟨5, 7, game9, [3, 4, 0, 1, 2], proof9⟩,
  ⟨6, 2, game2, [3, 4, 5, 7], proof2⟩,
  ⟨7, 5, game4, [0, 1, 2, 4, 6], proof4⟩] (by decide +kernel)

def game214 : Targets := [[0, 1, 2], [3, 4], [5, 6], [2, 4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof214 : Guarded game214 := Binary.certify game214 [
  ⟨0, 2, game3, [3, 4, 5, 6], proof3⟩,
  ⟨1, 2, game3, [3, 4, 5, 6], proof3⟩,
  ⟨2, 4, game3, [0, 1, 5, 6], proof3⟩,
  ⟨3, 4, game9, [5, 6, 0, 1, 2], proof9⟩,
  ⟨4, 3, game6, [0, 1, 2, 5, 6, 7], proof6⟩,
  ⟨5, 6, game9, [3, 4, 0, 1, 2], proof9⟩,
  ⟨6, 5, game6, [0, 1, 2, 3, 4, 7], proof6⟩,
  ⟨7, 2, game3, [3, 4, 5, 6], proof3⟩] (by decide +kernel)

def game215 : Targets := [[0, 1, 2], [3, 4, 5], [2, 5, 7], [4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof215 : Guarded game215 := Binary.certify game215 [
  ⟨0, 2, game4, [3, 5, 4, 6, 7], proof4⟩,
  ⟨1, 2, game4, [3, 5, 4, 6, 7], proof4⟩,
  ⟨2, 4, game3, [0, 1, 5, 7], proof3⟩,
  ⟨3, 2, game2, [6, 7, 4, 5], proof2⟩,
  ⟨4, 2, game3, [3, 5, 6, 7], proof3⟩,
  ⟨5, 2, game2, [6, 7, 4, 3], proof2⟩,
  ⟨6, 2, game2, [3, 5, 4, 7], proof2⟩,
  ⟨7, 2, game2, [3, 5, 4, 6], proof2⟩] (by decide +kernel)

def game216 : Targets := [[0, 1, 2], [3, 4, 5], [1, 3, 6, 7], [4, 6, 8], [2, 7, 8], [5, 7, 9], [8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof216 : Guarded game216 := Binary.certify game216 [
  ⟨0, 7, game31, [1, 2, 3, 5, 4, 9, 8, 6], proof31⟩,
  ⟨1, 7, game31, [0, 2, 3, 5, 4, 9, 8, 6], proof31⟩,
  ⟨2, 7, game31, [0, 1, 3, 5, 4, 9, 8, 6], proof31⟩,
  ⟨3, 8, game7, [0, 2, 1, 4, 5, 6, 7, 9], proof7⟩,
  ⟨4, 8, game213, [0, 2, 1, 9, 7, 5, 6, 3], proof213⟩,
  ⟨5, 8, game214, [0, 2, 1, 4, 3, 9, 7, 6], proof214⟩,
  ⟨6, 8, game215, [0, 2, 1, 4, 5, 3, 9, 7], proof215⟩,
  ⟨7, 8, game7, [0, 2, 1, 9, 5, 6, 3, 4], proof7⟩,
  ⟨8, 9, game77, [0, 2, 1, 5, 4, 3, 7, 6], proof77⟩,
  ⟨9, 8, game213, [0, 2, 1, 4, 3, 5, 6, 7], proof213⟩] (by decide +kernel)

def game217 : Targets := [[0, 1, 2, 3], [4, 5, 6, 7], [1, 4, 8], [2, 5, 9], [3, 7, 9], [3, 4, 10], [2, 6, 10], [8, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof217 : Guarded game217 := Binary.certify game217 [
  ⟨0, 2, game171, [5, 6, 4, 7, 1, 8, 9, 3, 10], proof171⟩,
  ⟨1, 2, game132, [5, 6, 7, 4, 9, 3, 10, 8], proof132⟩,
  ⟨2, 9, game154, [5, 7, 4, 6, 0, 1, 3, 8, 10], proof154⟩,
  ⟨3, 9, game172, [5, 7, 4, 6, 0, 1, 2, 8, 10], proof172⟩,
  ⟨4, 3, game84, [1, 8, 7, 5, 6, 9, 10, 2], proof84⟩,
  ⟨5, 2, game138, [1, 4, 8, 6, 7, 9, 10, 3], proof138⟩,
  ⟨6, 2, game138, [1, 4, 8, 5, 7, 9, 10, 3], proof138⟩,
  ⟨7, 2, game75, [5, 6, 4, 1, 8, 9, 3, 10], proof75⟩,
  ⟨8, 3, game129, [1, 4, 7, 5, 6, 9, 10, 2], proof129⟩,
  ⟨9, 10, game140, [8, 1, 4, 0, 2, 3, 6, 5, 7], proof140⟩,
  ⟨10, 9, game144, [5, 7, 4, 6, 0, 1, 2, 3, 8], proof144⟩] (by decide +kernel)

def game218 : Targets := [[0, 1, 2], [1, 3, 4, 5], [3, 6, 7], [4, 6, 8], [2, 7, 8], [5, 7, 9], [1, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof218 : Guarded game218 := Binary.certify game218 [
  ⟨0, 1, game158, [5, 9, 7, 4, 6, 8, 3, 2], proof158⟩,
  ⟨1, 7, game31, [0, 2, 3, 5, 4, 9, 8, 6], proof31⟩,
  ⟨2, 1, game57, [5, 9, 7, 4, 6, 8, 3], proof57⟩,
  ⟨3, 1, game57, [5, 9, 7, 4, 8, 6, 2], proof57⟩,
  ⟨4, 1, game174, [5, 9, 7, 2, 8, 3, 6], proof174⟩,
  ⟨5, 7, game158, [0, 2, 1, 6, 4, 8, 3, 9], proof158⟩,
  ⟨6, 7, game160, [3, 5, 1, 4, 0, 2, 9, 8], proof160⟩,
  ⟨7, 8, game214, [0, 2, 1, 6, 3, 9, 5, 4], proof214⟩,
  ⟨8, 7, game161, [3, 5, 1, 4, 0, 2, 6, 9], proof161⟩,
  ⟨9, 7, game162, [3, 5, 1, 4, 0, 2, 6, 8], proof162⟩] (by decide +kernel)

def game219 : Targets := [[0, 1, 2, 3], [2, 4, 5], [6, 7], [3, 6, 8], [2, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof219 : Guarded game219 := Binary.certify game219 [
  ⟨0, 2, game2, [3, 8, 6, 7], proof2⟩,
  ⟨1, 2, game2, [3, 8, 6, 7], proof2⟩,
  ⟨2, 6, game86, [4, 5, 7, 8, 0, 1, 3], proof86⟩,
  ⟨3, 6, game199, [0, 1, 2, 4, 5, 7, 8], proof199⟩,
  ⟨4, 2, game2, [3, 8, 6, 7], proof2⟩,
  ⟨5, 2, game2, [3, 8, 6, 7], proof2⟩,
  ⟨6, 7, game16, [4, 5, 2, 0, 1, 3, 8], proof16⟩,
  ⟨7, 6, game201, [0, 1, 3, 2, 4, 5, 8], proof201⟩,
  ⟨8, 6, game201, [0, 1, 3, 2, 4, 5, 7], proof201⟩] (by decide +kernel)

def game220 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [4, 7, 8], [3, 9], [2, 5, 7, 9], [3, 4, 10], [2, 8, 10], [6, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof220 : Guarded game220 := Binary.certify game220 [
  ⟨0, 2, game219, [1, 5, 4, 6, 7, 8, 9, 3, 10], proof219⟩,
  ⟨1, 2, game75, [7, 8, 4, 5, 6, 9, 3, 10], proof75⟩,
  ⟨2, 3, game81, [1, 4, 6, 5, 8, 10, 7, 9], proof81⟩,
  ⟨3, 9, game124, [5, 6, 1, 4, 0, 2, 7, 8, 10], proof124⟩,
  ⟨4, 3, game78, [1, 6, 5, 8, 7, 10, 9, 2], proof78⟩,
  ⟨5, 2, game75, [7, 8, 4, 1, 6, 9, 3, 10], proof75⟩,
  ⟨6, 3, game78, [1, 4, 5, 10, 9, 8, 7, 2], proof78⟩,
  ⟨7, 3, game25, [1, 4, 5, 6, 8, 9, 2, 10], proof25⟩,
  ⟨8, 3, game80, [1, 4, 6, 5, 7, 10, 2, 9], proof80⟩,
  ⟨9, 3, game25, [1, 6, 4, 5, 10, 7, 8, 2], proof25⟩,
  ⟨10, 3, game80, [1, 6, 4, 5, 9, 8, 2, 7], proof80⟩] (by decide +kernel)

def game221 : Targets := [[0, 1, 2], [3, 4, 5], [1, 6, 7], [3, 6, 8], [2, 5, 7, 8], [4, 7, 9], [8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof221 : Guarded game221 := Binary.certify game221 [
  ⟨0, 7, game31, [1, 2, 4, 5, 3, 9, 8, 6], proof31⟩,
  ⟨1, 7, game31, [0, 2, 4, 5, 3, 9, 8, 6], proof31⟩,
  ⟨2, 7, game31, [0, 1, 4, 5, 3, 9, 8, 6], proof31⟩,
  ⟨3, 8, game7, [0, 2, 1, 5, 4, 6, 7, 9], proof7⟩,
  ⟨4, 8, game31, [3, 5, 0, 2, 1, 9, 7, 6], proof31⟩,
  ⟨5, 8, game7, [0, 2, 1, 3, 4, 6, 7, 9], proof7⟩,
  ⟨6, 8, game34, [3, 5, 4, 0, 2, 1, 9, 7], proof34⟩,
  ⟨7, 8, game28, [0, 2, 1, 3, 5, 4, 6, 9], proof28⟩,
  ⟨8, 9, game89, [4, 3, 5, 0, 2, 1, 6, 7], proof89⟩,
  ⟨9, 8, game34, [0, 2, 1, 3, 5, 4, 6, 7], proof34⟩] (by decide +kernel)

def game222 : Targets := [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 6, 7], [4, 6, 8], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof222 : Guarded game222 := Binary.certify game222 [
  ⟨0, 1, game32, [3, 4, 2, 7, 6, 5, 8], proof32⟩,
  ⟨1, 0, game32, [3, 5, 2, 6, 7, 4, 8], proof32⟩,
  ⟨2, 0, game90, [1, 3, 5, 4, 6, 8, 7], proof90⟩,
  ⟨3, 0, game32, [1, 5, 2, 6, 7, 4, 8], proof32⟩,
  ⟨4, 0, game90, [1, 3, 5, 2, 6, 7, 8], proof90⟩,
  ⟨5, 0, game206, [1, 3, 2, 6, 7, 4, 8], proof206⟩,
  ⟨6, 2, game38, [1, 3, 5, 0, 4, 7, 8], proof38⟩,
  ⟨7, 2, game38, [0, 3, 4, 1, 5, 6, 8], proof38⟩,
  ⟨8, 4, game38, [0, 1, 2, 3, 5, 6, 7], proof38⟩] (by decide +kernel)

def game223 : Targets := [[0, 1], [2, 3], [0, 4, 5], [2, 6, 7], [1, 4, 6, 8], [3, 5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof223 : Guarded game223 := Binary.certify game223 [
  ⟨0, 1, game55, [4, 5, 6, 7, 2, 8, 3], proof55⟩,
  ⟨1, 0, game43, [4, 8, 6, 5, 3, 7, 2], proof43⟩,
  ⟨2, 3, game55, [7, 6, 5, 4, 0, 8, 1], proof55⟩,
  ⟨3, 2, game43, [7, 8, 5, 6, 1, 4, 0], proof43⟩,
  ⟨4, 0, game43, [1, 8, 6, 5, 3, 7, 2], proof43⟩,
  ⟨5, 0, game210, [1, 4, 6, 8, 2, 3, 7], proof210⟩,
  ⟨6, 2, game210, [3, 7, 5, 8, 0, 1, 4], proof210⟩,
  ⟨7, 2, game43, [3, 8, 5, 6, 1, 4, 0], proof43⟩,
  ⟨8, 0, game90, [1, 4, 6, 5, 3, 7, 2], proof90⟩] (by decide +kernel)

end Cube5.Pattern

import Cube5.TemplatePart7

namespace Cube5.Pattern

def game256 : Targets := [[0, 1, 2], [2, 6], [3, 4, 5, 6], [5, 8], [2, 4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof256 : Guarded game256 := Binary.certify game256 [
  ⟨0, 2, game14, [3, 4, 6, 5, 8], proof14⟩,
  ⟨1, 2, game14, [3, 4, 6, 5, 8], proof14⟩,
  ⟨2, 6, game27, [0, 1, 4, 7, 8, 5], proof27⟩,
  ⟨3, 2, game2, [4, 6, 5, 8], proof2⟩,
  ⟨4, 2, game2, [3, 6, 5, 8], proof2⟩,
  ⟨5, 8, game50, [0, 1, 2, 3, 4, 6], proof50⟩,
  ⟨6, 2, game2, [3, 4, 5, 8], proof2⟩,
  ⟨7, 2, game14, [3, 4, 6, 5, 8], proof14⟩,
  ⟨8, 5, game74, [0, 1, 2, 4, 7, 6], proof74⟩] (by decide +kernel)

def game257 : Targets := [[0, 1, 2, 3], [0, 4, 5, 6], [3, 6, 8], [1, 7, 8], [5, 9], [2, 4, 7, 9], [6, 7, 10], [3, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof257 : Guarded game257 := Binary.certify game257 [
  ⟨0, 3, game254, [1, 8, 7, 2, 9, 4, 10, 6, 5], proof254⟩,
  ⟨1, 3, game192, [0, 4, 6, 5, 2, 7, 9, 10, 8], proof192⟩,
  ⟨2, 3, game99, [1, 8, 7, 0, 6, 5, 4, 10, 9], proof99⟩,
  ⟨3, 9, game124, [4, 5, 0, 6, 2, 1, 10, 7, 8], proof124⟩,
  ⟨4, 3, game103, [1, 8, 7, 0, 6, 5, 10, 2, 9], proof103⟩,
  ⟨5, 9, game52, [2, 0, 1, 3, 4, 6, 10, 7, 8], proof52⟩,
  ⟨6, 3, game207, [1, 8, 7, 0, 4, 5, 2, 9, 10], proof207⟩,
  ⟨7, 3, game243, [1, 8, 10, 6, 2, 4, 9, 0, 5], proof243⟩,
  ⟨8, 3, game192, [0, 4, 6, 5, 2, 7, 9, 10, 1], proof192⟩,
  ⟨9, 5, game255, [0, 2, 1, 3, 4, 7, 8, 6, 10], proof255⟩,
  ⟨10, 3, game256, [1, 8, 7, 0, 4, 5, 6, 2, 9], proof256⟩] (by decide +kernel)

def game258 : Targets := [[0, 1, 2], [3, 4], [2, 4, 5, 6], [6, 8], [2, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof258 : Guarded game258 := Binary.certify game258 [
  ⟨0, 2, game3, [3, 4, 6, 8], proof3⟩,
  ⟨1, 2, game3, [3, 4, 6, 8], proof3⟩,
  ⟨2, 6, game29, [0, 1, 3, 4, 7, 8], proof29⟩,
  ⟨3, 4, game6, [0, 1, 2, 6, 8, 7], proof6⟩,
  ⟨4, 3, game174, [0, 1, 2, 5, 6, 7, 8], proof174⟩,
  ⟨5, 2, game3, [3, 4, 6, 8], proof3⟩,
  ⟨6, 8, game6, [0, 1, 2, 3, 4, 5], proof6⟩,
  ⟨7, 2, game3, [3, 4, 6, 8], proof3⟩,
  ⟨8, 6, game27, [3, 4, 0, 1, 2, 7], proof27⟩] (by decide +kernel)

def game259 : Targets := [[0, 1, 2, 3], [2, 4], [3, 5, 6], [6, 8], [3, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof259 : Guarded game259 := Binary.certify game259 [
  ⟨0, 3, game3, [2, 4, 6, 8], proof3⟩,
  ⟨1, 3, game3, [2, 4, 6, 8], proof3⟩,
  ⟨2, 4, game174, [0, 1, 3, 5, 6, 7, 8], proof174⟩,
  ⟨3, 6, game27, [7, 8, 0, 1, 2, 4], proof27⟩,
  ⟨4, 2, game22, [5, 3, 6, 7, 8], proof22⟩,
  ⟨5, 3, game3, [2, 4, 6, 8], proof3⟩,
  ⟨6, 8, game23, [0, 1, 2, 3, 4, 5], proof23⟩,
  ⟨7, 3, game3, [2, 4, 6, 8], proof3⟩,
  ⟨8, 6, game23, [0, 1, 2, 3, 4, 7], proof23⟩] (by decide +kernel)

def game260 : Targets := [[0, 1, 2], [3, 4], [2, 7], [5, 6, 7], [2, 4, 6, 8]]
set_option maxHeartbeats 5000000 in
theorem proof260 : Guarded game260 := Binary.certify game260 [
  ⟨0, 2, game9, [3, 4, 5, 6, 7], proof9⟩,
  ⟨1, 2, game9, [3, 4, 5, 6, 7], proof9⟩,
  ⟨2, 7, game27, [0, 1, 6, 8, 4, 3], proof27⟩,
  ⟨3, 4, game50, [0, 1, 2, 5, 6, 7], proof50⟩,
  ⟨4, 3, game57, [0, 1, 2, 5, 6, 7, 8], proof57⟩,
  ⟨5, 2, game3, [3, 4, 6, 7], proof3⟩,
  ⟨6, 2, game3, [3, 4, 5, 7], proof3⟩,
  ⟨7, 2, game3, [3, 4, 5, 6], proof3⟩,
  ⟨8, 2, game9, [3, 4, 5, 6, 7], proof9⟩] (by decide +kernel)

def game261 : Targets := [[0, 1, 2, 3], [0, 4, 5], [1, 6, 7], [2, 4, 6, 8], [3, 5, 7, 9], [8, 9], [5, 6, 10], [3, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof261 : Guarded game261 := Binary.certify game261 [
  ⟨0, 3, game258, [1, 7, 6, 9, 8, 2, 4, 10, 5], proof258⟩,
  ⟨1, 6, game150, [4, 5, 0, 7, 3, 9, 2, 10, 8], proof150⟩,
  ⟨2, 3, game245, [1, 7, 6, 9, 8, 0, 5, 4, 10], proof245⟩,
  ⟨3, 8, game49, [2, 0, 1, 4, 5, 9, 7, 10, 6], proof49⟩,
  ⟨4, 5, game224, [7, 1, 6, 0, 3, 2, 10, 8, 9], proof224⟩,
  ⟨5, 6, game259, [1, 2, 0, 3, 4, 7, 9, 10, 8], proof259⟩,
  ⟨6, 8, game192, [2, 3, 0, 1, 9, 5, 7, 4, 10], proof192⟩,
  ⟨7, 5, game192, [0, 2, 3, 1, 4, 8, 6, 10, 9], proof192⟩,
  ⟨8, 9, game58, [7, 1, 6, 3, 10, 0, 5, 4, 2], proof58⟩,
  ⟨9, 8, game52, [2, 0, 1, 3, 4, 5, 10, 6, 7], proof52⟩,
  ⟨10, 3, game260, [1, 7, 6, 9, 8, 0, 4, 5, 2], proof260⟩] (by decide +kernel)

def game262 : Targets := [[0, 1, 2, 3], [0, 4, 5], [1, 4, 6], [5, 6], [2, 5, 7], [3, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof262 : Guarded game262 := Binary.certify game262 [
  ⟨0, 5, game21, [2, 1, 3, 4, 6, 7], proof21⟩,
  ⟨1, 5, game6, [0, 2, 3, 4, 6, 7], proof6⟩,
  ⟨2, 5, game21, [0, 1, 3, 4, 6, 7], proof21⟩,
  ⟨3, 5, game6, [0, 2, 1, 7, 6, 4], proof6⟩,
  ⟨4, 5, game24, [0, 2, 3, 1, 7, 6], proof24⟩,
  ⟨5, 6, game23, [1, 3, 0, 2, 4, 7], proof23⟩,
  ⟨6, 5, game23, [0, 2, 1, 3, 4, 7], proof23⟩,
  ⟨7, 5, game24, [0, 2, 1, 3, 4, 6], proof24⟩] (by decide +kernel)

def game263 : Targets := [[0, 1, 2], [3, 4, 5], [2, 5, 6], [5, 7]]
set_option maxHeartbeats 5000000 in
theorem proof263 : Guarded game263 := Binary.certify game263 [
  ⟨0, 5, game1, [1, 2], proof1⟩,
  ⟨1, 5, game1, [0, 2], proof1⟩,
  ⟨2, 5, game1, [0, 1], proof1⟩,
  ⟨3, 5, game5, [0, 1, 2], proof5⟩,
  ⟨4, 5, game5, [0, 1, 2], proof5⟩,
  ⟨5, 7, game27, [3, 4, 0, 1, 2, 6], proof27⟩,
  ⟨6, 5, game5, [0, 1, 2], proof5⟩,
  ⟨7, 5, game5, [0, 1, 2], proof5⟩] (by decide +kernel)

def game264 : Targets := [[0, 1, 2], [1, 3, 4], [2, 5, 6, 7], [4, 5, 8], [7, 8], [4, 6, 9], [1, 7, 9]]
set_option maxHeartbeats 5000000 in
theorem proof264 : Guarded game264 := Binary.certify game264 [
  ⟨0, 1, game43, [9, 6, 4, 2, 7, 5, 8], proof43⟩,
  ⟨1, 7, game251, [0, 2, 5, 8, 4, 6, 9, 3], proof251⟩,
  ⟨2, 1, game83, [9, 4, 6, 8, 7, 5], proof83⟩,
  ⟨3, 1, game43, [9, 6, 4, 2, 7, 5, 8], proof43⟩,
  ⟨4, 7, game30, [5, 8, 6, 9, 0, 2, 1, 3], proof30⟩,
  ⟨5, 7, game263, [0, 2, 1, 6, 9, 4, 3, 8], proof263⟩,
  ⟨6, 7, game263, [0, 2, 1, 5, 8, 4, 3, 9], proof263⟩,
  ⟨7, 8, game241, [5, 2, 6, 0, 1, 3, 4, 9], proof241⟩,
  ⟨8, 7, game263, [0, 2, 1, 6, 9, 4, 3, 5], proof263⟩,
  ⟨9, 7, game263, [0, 2, 1, 5, 8, 4, 3, 6], proof263⟩] (by decide +kernel)

def game265 : Targets := [[0, 1], [2, 3, 4], [3, 5, 6, 7], [6, 8], [4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof265 : Guarded game265 := Binary.certify game265 [
  ⟨0, 1, game43, [2, 3, 4, 5, 6, 7, 8], proof43⟩,
  ⟨1, 0, game43, [2, 3, 4, 5, 6, 7, 8], proof43⟩,
  ⟨2, 3, game27, [0, 1, 4, 7, 8, 6], proof27⟩,
  ⟨3, 4, game27, [0, 1, 5, 7, 6, 8], proof27⟩,
  ⟨4, 6, game29, [0, 1, 2, 3, 7, 8], proof29⟩,
  ⟨5, 3, game27, [0, 1, 4, 7, 8, 6], proof27⟩,
  ⟨6, 8, game11, [0, 1, 2, 4, 3, 5, 7], proof11⟩,
  ⟨7, 4, game27, [0, 1, 3, 5, 6, 8], proof27⟩,
  ⟨8, 6, game27, [0, 1, 2, 3, 4, 7], proof27⟩] (by decide +kernel)

def game266 : Targets := [[0, 1, 2], [3, 4, 5], [4, 6, 7], [5, 8], [2, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof266 : Guarded game266 := Binary.certify game266 [
  ⟨0, 2, game6, [6, 7, 4, 8, 5, 3], proof6⟩,
  ⟨1, 2, game6, [6, 7, 4, 8, 5, 3], proof6⟩,
  ⟨2, 5, game27, [0, 1, 4, 6, 7, 8], proof27⟩,
  ⟨3, 4, game6, [0, 1, 2, 5, 8, 7], proof6⟩,
  ⟨4, 5, game6, [0, 1, 2, 6, 7, 8], proof6⟩,
  ⟨5, 8, game87, [0, 1, 2, 6, 7, 4, 3], proof87⟩,
  ⟨6, 4, game6, [0, 1, 2, 5, 8, 7], proof6⟩,
  ⟨7, 5, game27, [4, 6, 0, 1, 2, 8], proof27⟩,
  ⟨8, 5, game50, [0, 1, 2, 4, 6, 7], proof50⟩] (by decide +kernel)

def game267 : Targets := [[0, 1, 2], [3, 4, 5], [4, 6, 7], [2, 8], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof267 : Guarded game267 := Binary.certify game267 [
  ⟨0, 2, game21, [3, 4, 5, 6, 7, 8], proof21⟩,
  ⟨1, 2, game21, [3, 4, 5, 6, 7, 8], proof21⟩,
  ⟨2, 8, game11, [0, 1, 3, 5, 4, 6, 7], proof11⟩,
  ⟨3, 2, game22, [6, 7, 4, 8, 5], proof22⟩,
  ⟨4, 5, game27, [6, 7, 0, 1, 2, 8], proof27⟩,
  ⟨5, 7, game27, [3, 4, 0, 1, 2, 8], proof27⟩,
  ⟨6, 2, game22, [3, 5, 4, 8, 7], proof22⟩,
  ⟨7, 5, game27, [4, 6, 0, 1, 2, 8], proof27⟩,
  ⟨8, 2, game22, [3, 4, 5, 6, 7], proof22⟩] (by decide +kernel)

def game268 : Targets := [[0, 1, 2], [3, 4, 5, 6], [4, 7], [2, 5, 8], [6, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof268 : Guarded game268 := Binary.certify game268 [
  ⟨0, 2, game24, [3, 5, 6, 4, 8, 7], proof24⟩,
  ⟨1, 2, game24, [3, 5, 6, 4, 8, 7], proof24⟩,
  ⟨2, 4, game27, [0, 1, 6, 7, 8, 5], proof27⟩,
  ⟨3, 2, game22, [5, 6, 4, 8, 7], proof22⟩,
  ⟨4, 7, game8, [0, 1, 2, 3, 6, 5, 8], proof8⟩,
  ⟨5, 2, game22, [3, 6, 4, 8, 7], proof22⟩,
  ⟨6, 4, game6, [0, 1, 2, 7, 8, 5], proof6⟩,
  ⟨7, 4, game6, [0, 1, 2, 6, 8, 5], proof6⟩,
  ⟨8, 4, game27, [6, 7, 0, 1, 2, 5], proof27⟩] (by decide +kernel)

def game269 : Targets := [[0, 1, 2], [3, 4, 5], [2, 7], [5, 8], [4, 6, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof269 : Guarded game269 := Binary.certify game269 [
  ⟨0, 2, game24, [6, 7, 4, 8, 3, 5], proof24⟩,
  ⟨1, 2, game24, [6, 7, 4, 8, 3, 5], proof24⟩,
  ⟨2, 7, game27, [0, 1, 3, 4, 5, 8], proof27⟩,
  ⟨3, 4, game27, [5, 8, 0, 1, 2, 7], proof27⟩,
  ⟨4, 5, game50, [0, 1, 2, 6, 8, 7], proof50⟩,
  ⟨5, 8, game27, [3, 4, 0, 1, 2, 7], proof27⟩,
  ⟨6, 2, game22, [3, 4, 5, 7, 8], proof22⟩,
  ⟨7, 2, game22, [3, 4, 5, 6, 8], proof22⟩,
  ⟨8, 5, game50, [0, 1, 2, 4, 6, 7], proof50⟩] (by decide +kernel)

def game270 : Targets := [[0, 1, 2], [3, 4, 5, 6], [4, 7, 8], [1, 5, 9], [6, 8, 9], [2, 6, 10], [5, 7, 10], [9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof270 : Guarded game270 := Binary.certify game270 [
  ⟨0, 9, game44, [1, 2, 8, 4, 7, 3, 6, 5, 10], proof44⟩,
  ⟨1, 9, game44, [0, 2, 8, 4, 7, 3, 6, 5, 10], proof44⟩,
  ⟨2, 9, game265, [0, 1, 8, 4, 7, 3, 6, 5, 10], proof265⟩,
  ⟨3, 5, game88, [0, 1, 2, 4, 7, 8, 10, 9, 6], proof88⟩,
  ⟨4, 9, game197, [0, 1, 2, 8, 7, 3, 6, 5, 10], proof197⟩,
  ⟨5, 9, game266, [0, 1, 2, 8, 4, 7, 3, 6, 10], proof266⟩,
  ⟨6, 9, game267, [0, 1, 2, 3, 4, 5, 8, 7, 10], proof267⟩,
  ⟨7, 9, game170, [0, 1, 2, 8, 4, 3, 5, 6, 10], proof170⟩,
  ⟨8, 9, game268, [0, 1, 2, 3, 4, 6, 5, 7, 10], proof268⟩,
  ⟨9, 10, game269, [0, 2, 1, 7, 4, 8, 3, 5, 6], proof269⟩,
  ⟨10, 9, game269, [0, 1, 2, 8, 4, 7, 3, 6, 5], proof269⟩] (by decide +kernel)

def game271 : Targets := [[0, 1, 2, 3]]
set_option maxHeartbeats 5000000 in
theorem proof271 : Guarded game271 := Binary.certify game271 [
  ⟨0, 1, game0, [], proof0⟩,
  ⟨1, 0, game0, [], proof0⟩,
  ⟨2, 0, game0, [], proof0⟩,
  ⟨3, 0, game0, [], proof0⟩] (by decide +kernel)

def game272 : Targets := [[0, 1, 2, 3], [4, 5], [3, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof272 : Guarded game272 := Binary.certify game272 [
  ⟨0, 3, game1, [4, 5], proof1⟩,
  ⟨1, 3, game1, [4, 5], proof1⟩,
  ⟨2, 3, game1, [4, 5], proof1⟩,
  ⟨3, 5, game5, [0, 1, 2], proof5⟩,
  ⟨4, 5, game271, [0, 1, 2, 3], proof271⟩,
  ⟨5, 4, game14, [0, 1, 2, 3, 6], proof14⟩,
  ⟨6, 3, game1, [4, 5], proof1⟩] (by decide +kernel)

def game273 : Targets := [[0, 1, 2, 3], [4, 5, 6], [2, 7], [3, 5, 8], [6, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof273 : Guarded game273 := Binary.certify game273 [
  ⟨0, 2, game21, [3, 5, 8, 4, 6, 7], proof21⟩,
  ⟨1, 2, game21, [3, 5, 8, 4, 6, 7], proof21⟩,
  ⟨2, 7, game8, [0, 1, 3, 4, 6, 5, 8], proof8⟩,
  ⟨3, 2, game22, [4, 6, 5, 7, 8], proof22⟩,
  ⟨4, 2, game22, [3, 8, 5, 7, 6], proof22⟩,
  ⟨5, 6, game23, [0, 1, 2, 3, 7, 8], proof23⟩,
  ⟨6, 7, game272, [0, 1, 2, 3, 4, 5, 8], proof272⟩,
  ⟨7, 2, game22, [3, 5, 8, 4, 6], proof22⟩,
  ⟨8, 6, game23, [0, 1, 2, 3, 7, 5], proof23⟩] (by decide +kernel)

def game274 : Targets := [[0, 1], [2, 3, 4, 5], [5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof274 : Guarded game274 := Binary.certify game274 [
  ⟨0, 1, game14, [2, 3, 4, 5, 6], proof14⟩,
  ⟨1, 0, game14, [2, 3, 4, 5, 6], proof14⟩,
  ⟨2, 5, game1, [0, 1], proof1⟩,
  ⟨3, 5, game1, [0, 1], proof1⟩,
  ⟨4, 5, game1, [0, 1], proof1⟩,
  ⟨5, 6, game9, [0, 1, 2, 3, 4], proof9⟩,
  ⟨6, 5, game1, [0, 1], proof1⟩] (by decide +kernel)

def game275 : Targets := [[0, 1, 2, 3], [3, 6], [4, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof275 : Guarded game275 := Binary.certify game275 [
  ⟨0, 3, game5, [4, 5, 6], proof5⟩,
  ⟨1, 3, game5, [4, 5, 6], proof5⟩,
  ⟨2, 3, game5, [4, 5, 6], proof5⟩,
  ⟨3, 6, game5, [0, 1, 2], proof5⟩,
  ⟨4, 3, game1, [5, 6], proof1⟩,
  ⟨5, 3, game1, [4, 6], proof1⟩,
  ⟨6, 3, game1, [4, 5], proof1⟩] (by decide +kernel)

def game276 : Targets := [[0, 1, 2, 3], [4, 5, 6], [2, 5, 7], [3, 6, 8], [7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof276 : Guarded game276 := Binary.certify game276 [
  ⟨0, 2, game6, [4, 5, 6, 7, 8, 3], proof6⟩,
  ⟨1, 2, game6, [4, 5, 6, 7, 8, 3], proof6⟩,
  ⟨2, 5, game6, [0, 1, 3, 7, 8, 6], proof6⟩,
  ⟨3, 6, game6, [0, 1, 2, 8, 7, 5], proof6⟩,
  ⟨4, 5, game272, [0, 1, 2, 3, 7, 8, 6], proof272⟩,
  ⟨5, 7, game272, [0, 1, 2, 3, 4, 6, 8], proof272⟩,
  ⟨6, 7, game274, [4, 5, 0, 1, 2, 3, 8], proof274⟩,
  ⟨7, 8, game275, [0, 1, 3, 2, 4, 6, 5], proof275⟩,
  ⟨8, 7, game275, [0, 1, 2, 3, 4, 5, 6], proof275⟩] (by decide +kernel)

def game277 : Targets := [[0, 1, 2, 3], [2, 5], [4, 5, 6, 7], [6, 8], [3, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof277 : Guarded game277 := Binary.certify game277 [
  ⟨0, 2, game24, [4, 5, 7, 6, 3, 8], proof24⟩,
  ⟨1, 2, game24, [4, 5, 7, 6, 3, 8], proof24⟩,
  ⟨2, 5, game6, [0, 1, 3, 6, 8, 7], proof6⟩,
  ⟨3, 6, game27, [7, 8, 0, 1, 2, 5], proof27⟩,
  ⟨4, 2, game22, [3, 7, 8, 5, 6], proof22⟩,
  ⟨5, 2, game22, [3, 7, 8, 4, 6], proof22⟩,
  ⟨6, 8, game275, [0, 1, 3, 2, 4, 7, 5], proof275⟩,
  ⟨7, 6, game23, [0, 1, 2, 3, 5, 8], proof23⟩,
  ⟨8, 6, game23, [0, 1, 2, 3, 5, 7], proof23⟩] (by decide +kernel)

def game278 : Targets := [[0, 1, 2, 3], [4, 5, 6, 7], [1, 5, 8], [2, 6, 9], [1, 7, 9], [3, 7, 10], [6, 8, 10], [9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof278 : Guarded game278 := Binary.certify game278 [
  ⟨0, 1, game121, [4, 5, 7, 6, 3, 10, 2, 9, 8], proof121⟩,
  ⟨1, 9, game268, [0, 2, 3, 4, 5, 7, 6, 8, 10], proof268⟩,
  ⟨2, 6, game75, [5, 8, 1, 0, 3, 10, 9, 7], proof75⟩,
  ⟨3, 7, game108, [0, 1, 2, 5, 8, 9, 10, 6], proof108⟩,
  ⟨4, 6, game219, [0, 2, 1, 3, 5, 8, 10, 9, 7], proof219⟩,
  ⟨5, 9, game273, [0, 2, 1, 3, 4, 7, 6, 8, 10], proof273⟩,
  ⟨6, 9, game276, [0, 2, 1, 3, 4, 5, 7, 8, 10], proof276⟩,
  ⟨7, 9, game273, [0, 2, 3, 1, 4, 5, 6, 10, 8], proof273⟩,
  ⟨8, 9, game277, [0, 2, 1, 3, 4, 5, 6, 7, 10], proof277⟩,
  ⟨9, 10, game144, [0, 3, 1, 2, 4, 5, 6, 7, 8], proof144⟩,
  ⟨10, 9, game277, [0, 2, 3, 1, 4, 7, 6, 5, 8], proof277⟩] (by decide +kernel)

def game279 : Targets := [[0, 1, 2], [1, 3, 4, 5], [2, 6, 7], [3, 6, 8], [2, 5, 8, 9], [1, 7, 10], [8, 10], [4, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof279 : Guarded game279 := Binary.certify game279 [
  ⟨0, 1, game149, [7, 2, 6, 4, 9, 10, 5, 8, 3], proof149⟩,
  ⟨1, 10, game152, [4, 5, 3, 9, 2, 8, 7, 6, 0], proof152⟩,
  ⟨2, 10, game155, [0, 1, 7, 6, 9, 5, 8, 4, 3], proof155⟩,
  ⟨3, 8, game151, [6, 2, 7, 9, 4, 10, 0, 1, 5], proof151⟩,
  ⟨4, 8, game245, [3, 5, 1, 9, 10, 6, 2, 7, 0], proof245⟩,
  ⟨5, 8, game151, [6, 2, 7, 9, 4, 10, 0, 1, 3], proof151⟩,
  ⟨6, 8, game153, [3, 5, 4, 1, 9, 10, 0, 2, 7], proof153⟩,
  ⟨7, 10, game191, [4, 5, 1, 3, 9, 2, 8, 0, 6], proof191⟩,
  ⟨8, 10, game114, [4, 1, 5, 3, 0, 2, 9, 7, 6], proof114⟩,
  ⟨9, 8, game154, [3, 5, 1, 4, 6, 2, 7, 0, 10], proof154⟩,
  ⟨10, 8, game61, [3, 5, 4, 1, 9, 6, 2, 7, 0], proof61⟩] (by decide +kernel)

def game280 : Targets := [[0, 1, 2, 3], [4, 5, 6, 7], [0, 4, 8], [2, 6, 8], [1, 5, 9], [3, 7, 9], [3, 6, 10], [8, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof280 : Guarded game280 := Binary.certify game280 [
  ⟨0, 3, game66, [1, 5, 9, 7, 6, 4, 10, 8, 2], proof66⟩,
  ⟨1, 3, game114, [7, 4, 6, 5, 0, 8, 2, 10, 9], proof114⟩,
  ⟨2, 3, game66, [1, 5, 9, 7, 4, 6, 10, 8, 0], proof66⟩,
  ⟨3, 8, game170, [0, 2, 1, 10, 6, 4, 7, 5, 9], proof170⟩,
  ⟨4, 6, game114, [2, 1, 3, 0, 5, 9, 7, 10, 8], proof114⟩,
  ⟨5, 6, game66, [4, 0, 8, 2, 3, 1, 10, 9, 7], proof66⟩,
  ⟨6, 8, game169, [0, 2, 3, 1, 4, 5, 7, 10, 9], proof169⟩,
  ⟨7, 3, game49, [1, 9, 5, 10, 8, 0, 4, 2, 6], proof49⟩,
  ⟨8, 9, game144, [5, 7, 6, 4, 1, 3, 0, 2, 10], proof144⟩,
  ⟨9, 8, game144, [0, 2, 3, 1, 4, 6, 5, 7, 10], proof144⟩,
  ⟨10, 3, game168, [1, 5, 9, 7, 4, 6, 0, 8, 2], proof168⟩] (by decide +kernel)

def game281 : Targets := [[0, 1], [2, 3, 4], [2, 5, 6], [3, 7, 8], [4, 9], [0, 5, 7, 9], [1, 6, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof281 : Guarded game281 := Binary.certify game281 [
  ⟨0, 1, game237, [6, 2, 5, 8, 3, 7, 4, 9], proof237⟩,
  ⟨1, 0, game237, [5, 2, 6, 7, 3, 8, 4, 9], proof237⟩,
  ⟨2, 9, game30, [0, 1, 5, 6, 7, 8, 3, 4], proof30⟩,
  ⟨3, 9, game30, [0, 1, 7, 8, 5, 6, 2, 4], proof30⟩,
  ⟨4, 9, game53, [0, 1, 5, 6, 2, 7, 8, 3], proof53⟩,
  ⟨5, 9, game31, [0, 1, 7, 8, 3, 6, 2, 4], proof31⟩,
  ⟨6, 9, game31, [0, 1, 7, 8, 3, 5, 2, 4], proof31⟩,
  ⟨7, 9, game31, [0, 1, 5, 6, 2, 8, 3, 4], proof31⟩,
  ⟨8, 9, game31, [0, 1, 5, 6, 2, 7, 3, 4], proof31⟩,
  ⟨9, 4, game237, [2, 5, 6, 3, 7, 8, 0, 1], proof237⟩] (by decide +kernel)

def game282 : Targets := [[0, 1, 2], [3, 4, 5], [1, 4, 6, 7], [2, 8], [5, 6, 8], [2, 4, 9], [7, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof282 : Guarded game282 := Binary.certify game282 [
  ⟨0, 2, game250, [3, 4, 5, 9, 7, 8, 1, 6], proof250⟩,
  ⟨1, 2, game56, [3, 4, 5, 9, 7, 8, 6], proof56⟩,
  ⟨2, 8, game161, [6, 7, 4, 1, 3, 5, 0, 9], proof161⟩,
  ⟨3, 2, game43, [9, 7, 8, 1, 4, 6, 5], proof43⟩,
  ⟨4, 2, game32, [3, 5, 1, 7, 6, 9, 8], proof32⟩,
  ⟨5, 2, game55, [3, 4, 9, 7, 8, 1, 6], proof55⟩,
  ⟨6, 2, game38, [1, 4, 7, 3, 5, 9, 8], proof38⟩,
  ⟨7, 2, game32, [9, 8, 1, 4, 6, 3, 5], proof32⟩,
  ⟨8, 2, game55, [9, 7, 3, 4, 5, 1, 6], proof55⟩,
  ⟨9, 2, game43, [3, 4, 5, 1, 7, 6, 8], proof43⟩] (by decide +kernel)

def game283 : Targets := [[0, 1, 2, 3], [2, 6], [4, 5, 6], [3, 5, 8], [2, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof283 : Guarded game283 := Binary.certify game283 [
  ⟨0, 2, game4, [3, 8, 5, 4, 6], proof4⟩,
  ⟨1, 2, game4, [3, 8, 5, 4, 6], proof4⟩,
  ⟨2, 6, game6, [0, 1, 3, 7, 8, 5], proof6⟩,
  ⟨3, 2, game2, [4, 6, 5, 8], proof2⟩,
  ⟨4, 2, game2, [3, 8, 5, 6], proof2⟩,
  ⟨5, 2, game3, [3, 8, 4, 6], proof3⟩,
  ⟨6, 2, game2, [3, 8, 5, 4], proof2⟩,
  ⟨7, 2, game4, [3, 8, 5, 4, 6], proof4⟩,
  ⟨8, 2, game2, [4, 6, 5, 3], proof2⟩] (by decide +kernel)

def game284 : Targets := [[0, 1, 2, 3], [0, 4, 5, 6], [3, 6, 8], [1, 7, 8], [2, 5, 9], [4, 7, 9], [5, 8, 10], [3, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof284 : Guarded game284 := Binary.certify game284 [
  ⟨0, 3, game49, [1, 8, 7, 10, 5, 2, 9, 6, 4], proof49⟩,
  ⟨1, 3, game202, [0, 6, 5, 4, 10, 8, 2, 9, 7], proof202⟩,
  ⟨2, 3, game172, [0, 6, 5, 4, 1, 8, 7, 10, 9], proof172⟩,
  ⟨3, 8, game224, [1, 0, 2, 6, 4, 5, 7, 9, 10], proof224⟩,
  ⟨4, 3, game103, [0, 6, 5, 1, 8, 7, 10, 2, 9], proof103⟩,
  ⟨5, 8, game66, [6, 0, 4, 1, 3, 2, 7, 9, 10], proof66⟩,
  ⟨6, 3, game49, [1, 8, 7, 10, 5, 0, 4, 2, 9], proof49⟩,
  ⟨7, 8, game232, [1, 0, 3, 2, 6, 5, 4, 10, 9], proof232⟩,
  ⟨8, 9, game116, [7, 1, 10, 5, 2, 0, 3, 4, 6], proof116⟩,
  ⟨9, 8, game116, [7, 4, 10, 3, 6, 0, 5, 1, 2], proof116⟩,
  ⟨10, 3, game283, [0, 6, 5, 4, 1, 7, 8, 2, 9], proof283⟩] (by decide +kernel)

def game285 : Targets := [[0, 1, 2], [3, 4, 5], [0, 6, 7], [3, 6, 8], [2, 5, 7, 8], [4, 7, 9], [1, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof285 : Guarded game285 := Binary.certify game285 [
  ⟨0, 7, game7, [4, 5, 3, 2, 1, 6, 8, 9], proof7⟩,
  ⟨1, 7, game31, [0, 2, 4, 5, 3, 9, 8, 6], proof31⟩,
  ⟨2, 7, game7, [4, 5, 3, 0, 1, 6, 8, 9], proof7⟩,
  ⟨3, 7, game31, [4, 5, 0, 2, 1, 6, 8, 9], proof31⟩,
  ⟨4, 7, game7, [0, 2, 1, 5, 3, 9, 8, 6], proof7⟩,
  ⟨5, 7, game7, [0, 2, 1, 4, 3, 9, 8, 6], proof7⟩,
  ⟨6, 7, game34, [0, 2, 1, 4, 5, 3, 9, 8], proof34⟩,
  ⟨7, 8, game28, [1, 2, 0, 3, 5, 4, 6, 9], proof28⟩,
  ⟨8, 7, game28, [0, 2, 1, 4, 5, 3, 9, 6], proof28⟩,
  ⟨9, 7, game34, [4, 5, 3, 0, 2, 1, 6, 8], proof34⟩] (by decide +kernel)

def game286 : Targets := [[0, 1], [2, 3], [4, 5, 6], [3, 6, 8], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof286 : Guarded game286 := Binary.certify game286 [
  ⟨0, 1, game32, [2, 3, 4, 5, 6, 7, 8], proof32⟩,
  ⟨1, 0, game32, [2, 3, 4, 5, 6, 7, 8], proof32⟩,
  ⟨2, 3, game11, [0, 1, 4, 6, 5, 7, 8], proof11⟩,
  ⟨3, 2, game206, [0, 1, 4, 5, 6, 7, 8], proof206⟩,
  ⟨4, 3, game27, [0, 1, 7, 8, 5, 6], proof27⟩,
  ⟨5, 3, game29, [0, 1, 4, 6, 7, 8], proof29⟩,
  ⟨6, 3, game27, [0, 1, 7, 8, 5, 4], proof27⟩,
  ⟨7, 3, game27, [0, 1, 4, 6, 5, 8], proof27⟩,
  ⟨8, 3, game27, [0, 1, 4, 6, 5, 7], proof27⟩] (by decide +kernel)

def game287 : Targets := [[0, 1, 2], [3, 4], [2, 5, 6], [4, 6, 8], [2, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof287 : Guarded game287 := Binary.certify game287 [
  ⟨0, 2, game2, [6, 8, 4, 3], proof2⟩,
  ⟨1, 2, game2, [6, 8, 4, 3], proof2⟩,
  ⟨2, 4, game29, [0, 1, 5, 6, 7, 8], proof29⟩,
  ⟨3, 4, game199, [0, 1, 2, 5, 6, 7, 8], proof199⟩,
  ⟨4, 3, game174, [0, 1, 2, 5, 6, 7, 8], proof174⟩,
  ⟨5, 2, game2, [6, 8, 4, 3], proof2⟩,
  ⟨6, 4, game74, [0, 1, 2, 7, 8, 5], proof74⟩,
  ⟨7, 2, game2, [6, 8, 4, 3], proof2⟩,
  ⟨8, 4, game74, [0, 1, 2, 5, 6, 7], proof74⟩] (by decide +kernel)

end Cube5.Pattern

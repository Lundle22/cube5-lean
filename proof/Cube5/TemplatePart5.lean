import Cube5.TemplatePart4

namespace Cube5.Pattern

def game160 : Targets := [[0, 1, 2, 3], [2, 4, 5], [3, 7], [2, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof160 : Guarded game160 := Binary.certify game160 [
  ⟨0, 2, game1, [3, 7], proof1⟩,
  ⟨1, 2, game1, [3, 7], proof1⟩,
  ⟨2, 3, game3, [4, 5, 6, 7], proof3⟩,
  ⟨3, 7, game4, [0, 1, 2, 4, 5], proof4⟩,
  ⟨4, 2, game1, [3, 7], proof1⟩,
  ⟨5, 2, game1, [3, 7], proof1⟩,
  ⟨6, 2, game1, [3, 7], proof1⟩,
  ⟨7, 3, game2, [4, 5, 2, 6], proof2⟩] (by decide +kernel)

def game161 : Targets := [[0, 1, 2, 3], [2, 4, 5], [3, 6], [2, 7]]
set_option maxHeartbeats 5000000 in
theorem proof161 : Guarded game161 := Binary.certify game161 [
  ⟨0, 2, game1, [3, 6], proof1⟩,
  ⟨1, 2, game1, [3, 6], proof1⟩,
  ⟨2, 7, game27, [4, 5, 0, 1, 3, 6], proof27⟩,
  ⟨3, 6, game74, [0, 1, 2, 4, 5, 7], proof74⟩,
  ⟨4, 2, game1, [3, 6], proof1⟩,
  ⟨5, 2, game1, [3, 6], proof1⟩,
  ⟨6, 3, game2, [4, 5, 2, 7], proof2⟩,
  ⟨7, 2, game1, [3, 6], proof1⟩] (by decide +kernel)

def game162 : Targets := [[0, 1, 2, 3], [2, 4, 5], [2, 7], [3, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof162 : Guarded game162 := Binary.certify game162 [
  ⟨0, 2, game5, [3, 6, 7], proof5⟩,
  ⟨1, 2, game5, [3, 6, 7], proof5⟩,
  ⟨2, 7, game9, [4, 5, 0, 1, 3], proof9⟩,
  ⟨3, 2, game1, [6, 7], proof1⟩,
  ⟨4, 2, game5, [3, 6, 7], proof5⟩,
  ⟨5, 2, game5, [3, 6, 7], proof5⟩,
  ⟨6, 2, game1, [3, 7], proof1⟩,
  ⟨7, 2, game1, [3, 6], proof1⟩] (by decide +kernel)

def game163 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [2, 4, 7], [3, 5, 8], [6, 7, 8], [6, 9], [3, 7, 9]]
set_option maxHeartbeats 5000000 in
theorem proof163 : Guarded game163 := Binary.certify game163 [
  ⟨0, 3, game157, [1, 5, 4, 6, 2, 7, 8, 9], proof157⟩,
  ⟨1, 6, game158, [5, 8, 3, 4, 2, 7, 0, 9], proof158⟩,
  ⟨2, 6, game159, [0, 1, 3, 5, 8, 4, 7, 9], proof159⟩,
  ⟨3, 6, game31, [5, 8, 0, 1, 2, 9, 7, 4], proof31⟩,
  ⟨4, 6, game160, [0, 1, 3, 2, 5, 8, 9, 7], proof160⟩,
  ⟨5, 6, game157, [0, 1, 2, 3, 4, 7, 9, 8], proof157⟩,
  ⟨6, 9, game81, [0, 2, 3, 1, 7, 8, 4, 5], proof81⟩,
  ⟨7, 6, game161, [0, 1, 3, 2, 5, 8, 4, 9], proof161⟩,
  ⟨8, 6, game157, [0, 1, 2, 3, 4, 7, 9, 5], proof157⟩,
  ⟨9, 6, game162, [0, 1, 3, 2, 5, 8, 4, 7], proof162⟩] (by decide +kernel)

def game164 : Targets := [[0, 1, 2], [1, 3, 4], [5, 6, 7], [2, 4, 7, 9], [5, 8, 9], [2, 6, 10], [4, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof164 : Guarded game164 := Binary.certify game164 [
  ⟨0, 2, game13, [1, 3, 4, 6, 7, 5, 10, 8, 9], proof13⟩,
  ⟨1, 2, game7, [6, 7, 5, 3, 4, 9, 8, 10], proof7⟩,
  ⟨2, 4, game31, [0, 1, 8, 9, 5, 10, 6, 7], proof31⟩,
  ⟨3, 2, game7, [6, 7, 5, 1, 4, 9, 8, 10], proof7⟩,
  ⟨4, 2, game31, [1, 3, 6, 7, 5, 10, 8, 9], proof31⟩,
  ⟨5, 2, game31, [6, 7, 1, 3, 4, 9, 8, 10], proof31⟩,
  ⟨6, 2, game7, [1, 3, 4, 7, 5, 10, 8, 9], proof7⟩,
  ⟨7, 2, game7, [1, 3, 4, 6, 5, 10, 8, 9], proof7⟩,
  ⟨8, 2, game28, [1, 3, 4, 6, 7, 5, 10, 9], proof28⟩,
  ⟨9, 2, game34, [1, 3, 4, 6, 7, 5, 10, 8], proof34⟩,
  ⟨10, 2, game34, [6, 7, 5, 1, 3, 4, 9, 8], proof34⟩] (by decide +kernel)

def game165 : Targets := [[0, 1, 2], [3, 4], [5, 6, 7], [2, 4, 7, 9], [1, 5, 8, 9], [2, 6, 10], [4, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof165 : Guarded game165 := Binary.certify game165 [
  ⟨0, 2, game20, [6, 7, 5, 1, 9, 8, 3, 4, 10], proof20⟩,
  ⟨1, 2, game7, [6, 7, 5, 3, 4, 9, 8, 10], proof7⟩,
  ⟨2, 4, game45, [8, 9, 1, 5, 0, 10, 6, 7], proof45⟩,
  ⟨3, 4, game37, [8, 9, 1, 5, 0, 2, 7, 6, 10], proof37⟩,
  ⟨4, 3, game58, [0, 1, 2, 8, 10, 5, 6, 7, 9], proof58⟩,
  ⟨5, 2, game31, [6, 7, 1, 9, 8, 3, 4, 10], proof31⟩,
  ⟨6, 2, game45, [1, 9, 5, 8, 7, 3, 4, 10], proof45⟩,
  ⟨7, 2, game45, [1, 9, 5, 8, 6, 3, 4, 10], proof45⟩,
  ⟨8, 4, game36, [0, 1, 2, 9, 5, 10, 6, 7], proof36⟩,
  ⟨9, 2, game7, [6, 7, 5, 3, 4, 1, 8, 10], proof7⟩,
  ⟨10, 4, game46, [8, 9, 1, 5, 0, 2, 7, 6], proof46⟩] (by decide +kernel)

def game166 : Targets := [[0, 1, 2], [1, 3, 4], [5, 6], [5, 7, 8], [4, 6, 9], [4, 8, 10], [2, 7, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof166 : Guarded game166 := Binary.certify game166 [
  ⟨0, 4, game45, [9, 10, 2, 7, 1, 6, 5, 8], proof45⟩,
  ⟨1, 4, game45, [9, 10, 2, 7, 0, 6, 5, 8], proof45⟩,
  ⟨2, 4, game31, [0, 1, 9, 10, 7, 6, 5, 8], proof31⟩,
  ⟨3, 4, game20, [0, 1, 2, 9, 10, 7, 6, 5, 8], proof20⟩,
  ⟨4, 6, game59, [3, 1, 0, 2, 5, 7, 8, 9, 10], proof59⟩,
  ⟨5, 6, game69, [0, 1, 2, 3, 4, 9, 7, 10, 8], proof69⟩,
  ⟨6, 5, game66, [0, 2, 1, 7, 10, 9, 3, 4, 8], proof66⟩,
  ⟨7, 5, game49, [0, 1, 2, 3, 4, 6, 9, 8, 10], proof49⟩,
  ⟨8, 5, game66, [0, 2, 1, 7, 9, 10, 3, 4, 6], proof66⟩,
  ⟨9, 4, game7, [0, 1, 2, 6, 5, 10, 7, 8], proof7⟩,
  ⟨10, 4, game7, [0, 1, 2, 6, 5, 9, 7, 8], proof7⟩] (by decide +kernel)

def game167 : Targets := [[0, 1, 2, 3], [0, 4, 5, 6], [1, 7, 8], [3, 5, 8, 9], [2, 6, 7, 10], [4, 9, 10], [5, 7, 11], [2, 9, 11], [6, 8, 12], [3, 10, 12]]
set_option maxHeartbeats 5000000 in
theorem proof167 : Guarded game167 := Binary.certify game167 [
  ⟨0, 2, game164, [1, 7, 8, 11, 5, 10, 12, 3, 4, 9, 6], proof164⟩,
  ⟨1, 2, game26, [0, 5, 4, 6, 11, 7, 10, 9, 12, 3, 8], proof26⟩,
  ⟨2, 7, game165, [1, 0, 3, 11, 9, 6, 12, 8, 4, 5, 10], proof165⟩,
  ⟨3, 7, game166, [1, 2, 0, 11, 9, 12, 10, 6, 8, 4, 5], proof166⟩,
  ⟨4, 5, game26, [0, 2, 1, 3, 11, 9, 8, 7, 12, 6, 10], proof26⟩,
  ⟨5, 7, game48, [1, 2, 0, 3, 11, 9, 6, 4, 12, 8, 10], proof48⟩,
  ⟨6, 7, game54, [1, 2, 0, 3, 11, 9, 12, 8, 4, 5, 10], proof54⟩,
  ⟨7, 8, game72, [1, 3, 0, 2, 12, 10, 5, 11, 4, 6, 9], proof72⟩,
  ⟨8, 7, game72, [1, 2, 0, 3, 11, 9, 6, 12, 4, 5, 10], proof72⟩,
  ⟨9, 7, game63, [11, 2, 1, 0, 3, 4, 10, 6, 12, 8, 5], proof63⟩,
  ⟨10, 7, game68, [1, 2, 0, 3, 11, 9, 6, 8, 12, 5, 4], proof68⟩,
  ⟨11, 2, game137, [0, 4, 6, 5, 1, 8, 7, 10, 9, 12, 3], proof137⟩,
  ⟨12, 3, game137, [0, 4, 5, 6, 1, 7, 8, 9, 10, 11, 2], proof137⟩] (by decide +kernel)

def game168 : Targets := [[0, 1, 2], [1, 3, 4, 5], [2, 7], [4, 6, 7], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof168 : Guarded game168 := Binary.certify game168 [
  ⟨0, 7, game14, [3, 4, 5, 1, 2], proof14⟩,
  ⟨1, 7, game9, [0, 2, 3, 4, 5], proof9⟩,
  ⟨2, 7, game14, [3, 4, 5, 1, 0], proof14⟩,
  ⟨3, 7, game4, [0, 2, 1, 4, 5], proof4⟩,
  ⟨4, 7, game4, [0, 2, 1, 3, 5], proof4⟩,
  ⟨5, 7, game4, [0, 2, 1, 3, 4], proof4⟩,
  ⟨6, 7, game18, [3, 4, 5, 1, 0, 2], proof18⟩,
  ⟨7, 2, game23, [1, 3, 4, 5, 6, 8], proof23⟩,
  ⟨8, 7, game18, [3, 4, 5, 1, 0, 2], proof18⟩] (by decide +kernel)

def game169 : Targets := [[0, 1, 2, 3], [4, 5, 6], [2, 7], [3, 5, 8], [2, 6, 8]]
set_option maxHeartbeats 5000000 in
theorem proof169 : Guarded game169 := Binary.certify game169 [
  ⟨0, 2, game4, [3, 8, 5, 4, 6], proof4⟩,
  ⟨1, 2, game4, [3, 8, 5, 4, 6], proof4⟩,
  ⟨2, 7, game90, [0, 1, 3, 4, 6, 5, 8], proof90⟩,
  ⟨3, 2, game2, [4, 6, 5, 8], proof2⟩,
  ⟨4, 2, game2, [3, 8, 5, 6], proof2⟩,
  ⟨5, 2, game3, [3, 8, 4, 6], proof3⟩,
  ⟨6, 2, game2, [3, 8, 5, 4], proof2⟩,
  ⟨7, 2, game4, [3, 8, 5, 4, 6], proof4⟩,
  ⟨8, 2, game2, [4, 6, 5, 3], proof2⟩] (by decide +kernel)

def game170 : Targets := [[0, 1, 2], [3, 4], [4, 5, 6, 7], [6, 8], [2, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof170 : Guarded game170 := Binary.certify game170 [
  ⟨0, 2, game23, [5, 7, 4, 6, 3, 8], proof23⟩,
  ⟨1, 2, game23, [5, 7, 4, 6, 3, 8], proof23⟩,
  ⟨2, 6, game29, [0, 1, 3, 4, 7, 8], proof29⟩,
  ⟨3, 4, game6, [0, 1, 2, 6, 8, 7], proof6⟩,
  ⟨4, 3, game90, [0, 1, 2, 5, 6, 7, 8], proof90⟩,
  ⟨5, 4, game6, [0, 1, 2, 6, 8, 7], proof6⟩,
  ⟨6, 8, game87, [0, 1, 2, 5, 7, 4, 3], proof87⟩,
  ⟨7, 6, game27, [3, 4, 0, 1, 2, 8], proof27⟩,
  ⟨8, 6, game27, [3, 4, 0, 1, 2, 7], proof27⟩] (by decide +kernel)

def game171 : Targets := [[0, 1, 2, 3], [2, 4, 5], [3, 6, 7], [5, 6, 8], [2, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof171 : Guarded game171 := Binary.certify game171 [
  ⟨0, 2, game4, [3, 7, 6, 5, 8], proof4⟩,
  ⟨1, 2, game4, [3, 7, 6, 5, 8], proof4⟩,
  ⟨2, 5, game6, [0, 1, 3, 8, 7, 6], proof6⟩,
  ⟨3, 2, game2, [5, 8, 6, 7], proof2⟩,
  ⟨4, 2, game4, [3, 7, 6, 5, 8], proof4⟩,
  ⟨5, 2, game2, [3, 7, 6, 8], proof2⟩,
  ⟨6, 2, game3, [3, 7, 5, 8], proof3⟩,
  ⟨7, 2, game2, [5, 8, 6, 3], proof2⟩,
  ⟨8, 2, game2, [3, 7, 6, 5], proof2⟩] (by decide +kernel)

def game172 : Targets := [[0, 1, 2, 3], [4, 5, 6], [2, 5, 7], [2, 8], [3, 6, 8]]
set_option maxHeartbeats 5000000 in
theorem proof172 : Guarded game172 := Binary.certify game172 [
  ⟨0, 2, game4, [3, 8, 6, 4, 5], proof4⟩,
  ⟨1, 2, game4, [3, 8, 6, 4, 5], proof4⟩,
  ⟨2, 8, game87, [0, 1, 3, 4, 6, 5, 7], proof87⟩,
  ⟨3, 2, game2, [4, 5, 6, 8], proof2⟩,
  ⟨4, 2, game2, [3, 8, 6, 5], proof2⟩,
  ⟨5, 2, game2, [3, 8, 6, 4], proof2⟩,
  ⟨6, 2, game3, [3, 8, 4, 5], proof3⟩,
  ⟨7, 2, game4, [3, 8, 6, 4, 5], proof4⟩,
  ⟨8, 2, game2, [4, 5, 6, 3], proof2⟩] (by decide +kernel)

def game173 : Targets := [[0, 1, 2], [1, 3, 4, 5], [2, 6, 7, 8], [3, 6, 9], [1, 8, 9], [2, 5, 10], [4, 7, 10], [9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof173 : Guarded game173 := Binary.certify game173 [
  ⟨0, 1, game168, [3, 6, 9, 8, 2, 7, 5, 10, 4], proof168⟩,
  ⟨1, 9, game169, [6, 8, 2, 7, 3, 4, 5, 0, 10], proof169⟩,
  ⟨2, 9, game170, [6, 8, 7, 0, 1, 3, 5, 4, 10], proof170⟩,
  ⟨3, 9, game171, [6, 8, 2, 7, 0, 1, 4, 10, 5], proof171⟩,
  ⟨4, 9, game154, [6, 8, 2, 7, 3, 1, 5, 0, 10], proof154⟩,
  ⟨5, 9, game172, [6, 8, 2, 7, 3, 1, 4, 0, 10], proof172⟩,
  ⟨6, 9, game52, [3, 1, 4, 5, 0, 2, 8, 7, 10], proof52⟩,
  ⟨7, 9, game99, [6, 8, 2, 3, 1, 4, 5, 0, 10], proof99⟩,
  ⟨8, 9, game52, [3, 1, 4, 5, 0, 2, 6, 7, 10], proof52⟩,
  ⟨9, 10, game144, [4, 5, 1, 3, 7, 2, 6, 8, 0], proof144⟩,
  ⟨10, 9, game144, [6, 8, 2, 7, 3, 1, 4, 5, 0], proof144⟩] (by decide +kernel)

def game174 : Targets := [[0, 1, 2], [2, 3, 4], [4, 6], [2, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof174 : Guarded game174 := Binary.certify game174 [
  ⟨0, 2, game1, [4, 6], proof1⟩,
  ⟨1, 2, game1, [4, 6], proof1⟩,
  ⟨2, 4, game3, [0, 1, 5, 6], proof3⟩,
  ⟨3, 2, game1, [4, 6], proof1⟩,
  ⟨4, 6, game2, [0, 1, 2, 3], proof2⟩,
  ⟨5, 2, game1, [4, 6], proof1⟩,
  ⟨6, 4, game2, [0, 1, 2, 5], proof2⟩] (by decide +kernel)

def game175 : Targets := [[0, 1, 2], [3, 4, 5], [1, 4, 6, 7], [2, 6, 8], [5, 7, 8], [4, 9], [2, 5, 9]]
set_option maxHeartbeats 5000000 in
theorem proof175 : Guarded game175 := Binary.certify game175 [
  ⟨0, 2, game157, [1, 6, 7, 4, 8, 5, 3, 9], proof157⟩,
  ⟨1, 9, game84, [0, 2, 3, 4, 5, 6, 8, 7], proof84⟩,
  ⟨2, 9, game85, [0, 1, 3, 5, 4, 8, 6, 7], proof85⟩,
  ⟨3, 4, game158, [0, 1, 2, 7, 5, 8, 9, 6], proof158⟩,
  ⟨4, 9, game84, [3, 5, 0, 1, 2, 7, 8, 6], proof84⟩,
  ⟨5, 9, game85, [3, 4, 0, 2, 1, 8, 7, 6], proof85⟩,
  ⟨6, 4, game57, [0, 1, 2, 7, 5, 8, 9], proof57⟩,
  ⟨7, 4, game174, [0, 1, 2, 6, 8, 9, 5], proof174⟩,
  ⟨8, 5, game55, [9, 4, 0, 1, 2, 7, 6], proof55⟩,
  ⟨9, 4, game57, [0, 1, 2, 7, 8, 5, 6], proof57⟩] (by decide +kernel)

def game176 : Targets := [[0, 1, 2, 3], [1, 4, 5], [2, 5, 6], [1, 7], [3, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof176 : Guarded game176 := Binary.certify game176 [
  ⟨0, 1, game4, [2, 5, 6, 3, 7], proof4⟩,
  ⟨1, 7, game6, [0, 3, 2, 4, 5, 6], proof6⟩,
  ⟨2, 1, game2, [3, 7, 6, 5], proof2⟩,
  ⟨3, 1, game2, [2, 5, 6, 7], proof2⟩,
  ⟨4, 1, game4, [2, 5, 6, 3, 7], proof4⟩,
  ⟨5, 1, game2, [3, 7, 6, 2], proof2⟩,
  ⟨6, 1, game3, [2, 5, 3, 7], proof3⟩,
  ⟨7, 1, game2, [2, 5, 6, 3], proof2⟩] (by decide +kernel)

def game177 : Targets := [[0, 1], [0, 2, 3], [4, 5, 6], [4, 7, 8], [1, 6, 9], [2, 5, 7, 9], [3, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof177 : Guarded game177 := Binary.certify game177 [
  ⟨0, 1, game78, [6, 4, 5, 3, 2, 8, 7, 9], proof78⟩,
  ⟨1, 0, game176, [2, 9, 7, 5, 3, 8, 4, 6], proof176⟩,
  ⟨2, 0, game138, [1, 9, 6, 3, 8, 4, 5, 7], proof138⟩,
  ⟨3, 0, game176, [2, 9, 5, 7, 1, 6, 4, 8], proof176⟩,
  ⟨4, 9, game30, [5, 6, 7, 8, 2, 3, 0, 1], proof30⟩,
  ⟨5, 9, game28, [2, 3, 0, 7, 8, 4, 1, 6], proof28⟩,
  ⟨6, 9, game28, [2, 3, 0, 7, 8, 4, 1, 5], proof28⟩,
  ⟨7, 9, game28, [2, 3, 0, 5, 6, 4, 1, 8], proof28⟩,
  ⟨8, 9, game28, [2, 3, 0, 5, 6, 4, 1, 7], proof28⟩,
  ⟨9, 1, game89, [0, 3, 2, 6, 5, 4, 8, 7], proof89⟩] (by decide +kernel)

def game178 : Targets := [[0, 1, 2], [1, 3, 4], [1, 5, 6], [2, 7], [4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof178 : Guarded game178 := Binary.certify game178 [
  ⟨0, 1, game2, [4, 6, 7, 2], proof2⟩,
  ⟨1, 7, game29, [0, 2, 3, 4, 5, 6], proof29⟩,
  ⟨2, 7, game74, [3, 4, 1, 5, 6, 0], proof74⟩,
  ⟨3, 1, game2, [4, 6, 7, 2], proof2⟩,
  ⟨4, 7, game74, [0, 2, 1, 5, 6, 3], proof74⟩,
  ⟨5, 1, game2, [4, 6, 7, 2], proof2⟩,
  ⟨6, 7, game74, [0, 2, 1, 3, 4, 5], proof74⟩,
  ⟨7, 2, game22, [3, 1, 4, 5, 6], proof22⟩] (by decide +kernel)

def game179 : Targets := [[0, 1, 2], [1, 3, 4], [5, 6, 7], [2, 5, 8], [2, 4, 6, 9], [7, 9], [3, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof179 : Guarded game179 := Binary.certify game179 [
  ⟨0, 2, game34, [1, 4, 3, 5, 6, 7, 8, 9], proof34⟩,
  ⟨1, 9, game31, [3, 4, 6, 7, 5, 0, 2, 8], proof31⟩,
  ⟨2, 9, game28, [3, 4, 1, 6, 7, 5, 0, 8], proof28⟩,
  ⟨3, 9, game7, [6, 7, 5, 4, 1, 8, 2, 0], proof7⟩,
  ⟨4, 9, game7, [6, 7, 5, 3, 1, 8, 2, 0], proof7⟩,
  ⟨5, 9, game31, [6, 7, 3, 4, 1, 8, 2, 0], proof31⟩,
  ⟨6, 9, game7, [3, 4, 1, 7, 5, 0, 2, 8], proof7⟩,
  ⟨7, 9, game7, [3, 4, 1, 6, 5, 0, 2, 8], proof7⟩,
  ⟨8, 9, game34, [3, 4, 1, 6, 7, 5, 0, 2], proof34⟩,
  ⟨9, 7, game178, [5, 2, 8, 0, 1, 6, 4, 3], proof178⟩] (by decide +kernel)

def game180 : Targets := [[0, 1, 2, 3], [4, 5, 6], [1, 4, 7, 8], [2, 5, 9], [3, 8, 9], [3, 6, 10], [7, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof180 : Guarded game180 := Binary.certify game180 [
  ⟨0, 3, game37, [1, 8, 4, 7, 6, 5, 10, 9, 2], proof37⟩,
  ⟨1, 3, game36, [2, 5, 9, 6, 4, 10, 7, 8], proof36⟩,
  ⟨2, 3, game46, [1, 8, 4, 7, 6, 5, 10, 9], proof46⟩,
  ⟨3, 9, game20, [0, 2, 1, 7, 8, 4, 10, 6, 5], proof20⟩,
  ⟨4, 3, game7, [1, 8, 7, 6, 5, 10, 9, 2], proof7⟩,
  ⟨5, 3, game45, [1, 8, 4, 7, 6, 2, 9, 10], proof45⟩,
  ⟨6, 3, game40, [1, 8, 7, 4, 10, 9, 2, 5], proof40⟩,
  ⟨7, 3, game7, [1, 8, 4, 10, 9, 6, 5, 2], proof7⟩,
  ⟨8, 3, game36, [1, 4, 7, 6, 5, 10, 9, 2], proof36⟩,
  ⟨9, 3, game45, [1, 8, 7, 4, 10, 2, 5, 6], proof45⟩,
  ⟨10, 3, game40, [1, 8, 4, 7, 6, 5, 2, 9], proof40⟩] (by decide +kernel)

def game181 : Targets := [[0, 1, 2, 3], [1, 5], [4, 5, 6, 7], [2, 6, 8], [3, 7, 9], [3, 6, 10], [8, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof181 : Guarded game181 := Binary.certify game181 [
  ⟨0, 3, game15, [9, 10, 8, 4, 7, 5, 6, 1, 2], proof15⟩,
  ⟨1, 5, game138, [0, 3, 2, 7, 9, 8, 6, 10], proof138⟩,
  ⟨2, 3, game67, [9, 10, 8, 4, 7, 5, 6, 1], proof67⟩,
  ⟨3, 6, game28, [0, 2, 1, 8, 10, 9, 5, 7], proof28⟩,
  ⟨4, 3, game7, [9, 10, 8, 1, 5, 2, 6, 7], proof7⟩,
  ⟨5, 1, game138, [2, 6, 8, 4, 7, 9, 10, 3], proof138⟩,
  ⟨6, 3, game28, [4, 7, 5, 9, 10, 8, 1, 2], proof28⟩,
  ⟨7, 3, game7, [9, 10, 8, 1, 5, 2, 6, 4], proof7⟩,
  ⟨8, 3, game62, [9, 10, 4, 7, 5, 6, 1, 2], proof62⟩,
  ⟨9, 3, game45, [4, 7, 5, 6, 1, 10, 8, 2], proof45⟩,
  ⟨10, 3, game45, [4, 7, 5, 6, 1, 9, 8, 2], proof45⟩] (by decide +kernel)

def game182 : Targets := [[0, 1, 2, 3], [3, 7], [4, 5, 6, 7], [2, 5, 8], [3, 6, 8]]
set_option maxHeartbeats 5000000 in
theorem proof182 : Guarded game182 := Binary.certify game182 [
  ⟨0, 3, game18, [4, 6, 7, 5, 2, 8], proof18⟩,
  ⟨1, 3, game18, [4, 6, 7, 5, 2, 8], proof18⟩,
  ⟨2, 3, game14, [4, 6, 7, 5, 8], proof14⟩,
  ⟨3, 7, game6, [0, 1, 2, 6, 8, 5], proof6⟩,
  ⟨4, 3, game4, [2, 8, 5, 6, 7], proof4⟩,
  ⟨5, 3, game9, [2, 8, 4, 6, 7], proof9⟩,
  ⟨6, 3, game4, [2, 8, 5, 4, 7], proof4⟩,
  ⟨7, 3, game4, [2, 8, 5, 4, 6], proof4⟩,
  ⟨8, 3, game14, [4, 6, 7, 5, 2], proof14⟩] (by decide +kernel)

def game183 : Targets := [[0, 1, 2, 3], [4, 5, 6, 7], [2, 6, 8], [3, 7, 9], [8, 9], [1, 5, 10], [3, 6, 10]]
set_option maxHeartbeats 5000000 in
theorem proof183 : Guarded game183 := Binary.certify game183 [
  ⟨0, 3, game20, [1, 10, 5, 4, 7, 6, 9, 8, 2], proof20⟩,
  ⟨1, 3, game45, [4, 7, 5, 6, 10, 9, 8, 2], proof45⟩,
  ⟨2, 6, game7, [5, 10, 1, 8, 9, 0, 3, 7], proof7⟩,
  ⟨3, 8, game170, [0, 2, 1, 9, 7, 4, 6, 5, 10], proof170⟩,
  ⟨4, 3, game7, [1, 10, 5, 9, 8, 7, 6, 2], proof7⟩,
  ⟨5, 3, game31, [1, 10, 4, 7, 6, 9, 8, 2], proof31⟩,
  ⟨6, 8, game172, [0, 2, 3, 1, 4, 7, 5, 9, 10], proof172⟩,
  ⟨7, 3, game7, [1, 10, 5, 9, 8, 4, 6, 2], proof7⟩,
  ⟨8, 9, game182, [4, 7, 5, 6, 0, 1, 3, 2, 10], proof182⟩,
  ⟨9, 8, game182, [0, 2, 1, 3, 4, 5, 6, 7, 10], proof182⟩,
  ⟨10, 3, game45, [4, 7, 5, 6, 1, 9, 8, 2], proof45⟩] (by decide +kernel)

def game184 : Targets := [[0, 1, 2, 3], [3, 6], [4, 5, 6], [2, 9], [7, 8, 9], [1, 5, 7, 10], [2, 6, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof184 : Guarded game184 := Binary.certify game184 [
  ⟨0, 2, game20, [8, 9, 7, 1, 10, 5, 3, 6, 4], proof20⟩,
  ⟨1, 2, game7, [8, 9, 7, 3, 6, 10, 5, 4], proof7⟩,
  ⟨2, 9, game168, [0, 1, 3, 7, 5, 10, 4, 6, 8], proof168⟩,
  ⟨3, 6, game46, [5, 10, 1, 7, 0, 2, 8, 9], proof46⟩,
  ⟨4, 6, game64, [5, 10, 1, 7, 0, 3, 2, 8, 9], proof64⟩,
  ⟨5, 6, game40, [0, 3, 1, 2, 10, 7, 8, 9], proof40⟩,
  ⟨6, 3, game129, [4, 5, 1, 7, 10, 9, 2, 8], proof129⟩,
  ⟨7, 2, game31, [8, 9, 1, 10, 5, 3, 6, 4], proof31⟩,
  ⟨8, 2, game45, [1, 10, 7, 5, 9, 3, 6, 4], proof45⟩,
  ⟨9, 2, game45, [1, 10, 7, 5, 8, 3, 6, 4], proof45⟩,
  ⟨10, 2, game7, [8, 9, 7, 3, 6, 1, 5, 4], proof7⟩] (by decide +kernel)

def game185 : Targets := [[0, 1, 2, 3], [4, 5, 6], [1, 5, 7], [2, 6, 8], [3, 6, 7, 9], [3, 10], [8, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof185 : Guarded game185 := Binary.certify game185 [
  ⟨0, 3, game13, [1, 7, 5, 9, 10, 8, 4, 6, 2], proof13⟩,
  ⟨1, 3, game7, [9, 10, 8, 7, 5, 2, 6, 4], proof7⟩,
  ⟨2, 3, game34, [1, 7, 5, 9, 10, 8, 4, 6], proof34⟩,
  ⟨3, 10, game49, [0, 2, 1, 8, 6, 4, 5, 9, 7], proof49⟩,
  ⟨4, 3, game34, [9, 10, 8, 1, 7, 5, 2, 6], proof34⟩,
  ⟨5, 3, game31, [1, 7, 9, 10, 8, 4, 6, 2], proof31⟩,
  ⟨6, 3, game28, [1, 7, 5, 9, 10, 8, 4, 2], proof28⟩,
  ⟨7, 3, game7, [9, 10, 8, 1, 5, 2, 6, 4], proof7⟩,
  ⟨8, 3, game31, [9, 10, 1, 7, 5, 2, 6, 4], proof31⟩,
  ⟨9, 3, game7, [1, 7, 5, 10, 8, 4, 6, 2], proof7⟩,
  ⟨10, 3, game7, [1, 7, 5, 9, 8, 4, 6, 2], proof7⟩] (by decide +kernel)

def game186 : Targets := [[0, 1, 2, 3], [4, 5, 6], [2, 6, 8], [3, 9], [7, 8, 9], [3, 6, 10], [1, 5, 7, 10]]
set_option maxHeartbeats 5000000 in
theorem proof186 : Guarded game186 := Binary.certify game186 [
  ⟨0, 3, game37, [1, 10, 5, 7, 4, 6, 9, 8, 2], proof37⟩,
  ⟨1, 3, game36, [2, 6, 8, 4, 5, 9, 7, 10], proof36⟩,
  ⟨2, 3, game46, [1, 10, 5, 7, 4, 6, 9, 8], proof46⟩,
  ⟨3, 9, game66, [0, 1, 2, 7, 5, 10, 8, 6, 4], proof66⟩,
  ⟨4, 3, game40, [1, 10, 7, 5, 9, 8, 2, 6], proof40⟩,
  ⟨5, 3, game7, [1, 10, 7, 4, 6, 9, 8, 2], proof7⟩,
  ⟨6, 3, game45, [1, 10, 5, 7, 4, 2, 8, 9], proof45⟩,
  ⟨7, 3, game7, [1, 10, 5, 9, 8, 4, 6, 2], proof7⟩,
  ⟨8, 3, game45, [1, 10, 7, 5, 9, 2, 6, 4], proof45⟩,
  ⟨9, 3, game40, [1, 10, 5, 7, 4, 6, 2, 8], proof40⟩,
  ⟨10, 3, game36, [1, 5, 7, 4, 6, 9, 8, 2], proof36⟩] (by decide +kernel)

def game187 : Targets := [[0, 1, 2, 3], [3, 6], [4, 5, 6, 7], [1, 5, 8], [2, 6, 9], [3, 7, 10], [8, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof187 : Guarded game187 := Binary.certify game187 [
  ⟨0, 3, game37, [4, 7, 5, 6, 1, 8, 2, 9, 10], proof37⟩,
  ⟨1, 3, game40, [4, 7, 6, 5, 2, 9, 10, 8], proof40⟩,
  ⟨2, 3, game40, [4, 7, 5, 6, 1, 8, 10, 9], proof40⟩,
  ⟨3, 6, game7, [0, 2, 1, 7, 10, 5, 8, 9], proof7⟩,
  ⟨4, 3, game36, [1, 5, 8, 7, 6, 10, 9, 2], proof36⟩,
  ⟨5, 3, game7, [4, 7, 6, 1, 8, 2, 9, 10], proof7⟩,
  ⟨6, 3, game7, [4, 7, 5, 2, 9, 1, 8, 10], proof7⟩,
  ⟨7, 3, game36, [1, 5, 8, 4, 6, 10, 9, 2], proof36⟩,
  ⟨8, 3, game45, [4, 7, 5, 6, 1, 10, 9, 2], proof45⟩,
  ⟨9, 3, game45, [4, 7, 6, 5, 2, 10, 8, 1], proof45⟩,
  ⟨10, 3, game46, [4, 7, 5, 6, 1, 8, 2, 9], proof46⟩] (by decide +kernel)

def game188 : Targets := [[0, 1, 2], [3, 4, 5], [0, 6, 7, 8], [4, 7, 10], [2, 3, 8, 10], [5, 8, 11], [1, 9, 10, 11], [2, 12], [3, 6, 9, 12], [7, 11, 12]]
set_option maxHeartbeats 5000000 in
theorem proof188 : Guarded game188 := Binary.certify game188 [
  ⟨0, 2, game180, [1, 9, 10, 11, 3, 4, 5, 6, 12, 7, 8], proof180⟩,
  ⟨1, 2, game180, [0, 6, 8, 7, 3, 5, 4, 9, 12, 11, 10], proof180⟩,
  ⟨2, 12, game181, [6, 0, 7, 8, 9, 1, 10, 11, 4, 5, 3], proof181⟩,
  ⟨3, 2, game183, [0, 6, 8, 7, 1, 9, 11, 10, 5, 4, 12], proof183⟩,
  ⟨4, 7, game184, [6, 9, 3, 12, 0, 1, 2, 11, 8, 5, 10], proof184⟩,
  ⟨5, 11, game184, [9, 6, 3, 12, 1, 0, 2, 7, 10, 4, 8], proof184⟩,
  ⟨6, 2, game123, [1, 9, 10, 11, 0, 7, 8, 3, 12, 4, 5], proof123⟩,
  ⟨7, 12, game185, [9, 1, 11, 10, 6, 0, 8, 2, 5, 3, 4], proof185⟩,
  ⟨8, 2, game186, [1, 9, 10, 11, 0, 6, 7, 3, 4, 5, 12], proof186⟩,
  ⟨9, 2, game123, [0, 6, 8, 7, 1, 11, 10, 3, 12, 5, 4], proof123⟩,
  ⟨10, 2, game186, [0, 6, 8, 7, 1, 9, 11, 3, 5, 4, 12], proof186⟩,
  ⟨11, 12, game185, [6, 0, 7, 8, 9, 1, 10, 2, 4, 3, 5], proof185⟩,
  ⟨12, 2, game187, [0, 6, 8, 7, 1, 9, 11, 10, 3, 5, 4], proof187⟩] (by decide +kernel)

def game189 : Targets := [[0, 1, 2, 3], [1, 4, 5], [2, 6, 7], [4, 6, 8], [7, 8], [5, 7, 9], [3, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof189 : Guarded game189 := Binary.certify game189 [
  ⟨0, 7, game36, [2, 1, 3, 5, 4, 9, 8, 6], proof36⟩,
  ⟨1, 7, game7, [0, 2, 3, 5, 4, 9, 8, 6], proof7⟩,
  ⟨2, 7, game36, [0, 1, 3, 5, 4, 9, 8, 6], proof36⟩,
  ⟨3, 7, game7, [0, 2, 1, 9, 8, 5, 4, 6], proof7⟩,
  ⟨4, 7, game45, [0, 2, 1, 3, 5, 6, 8, 9], proof45⟩,
  ⟨5, 7, game40, [0, 2, 3, 1, 9, 8, 6, 4], proof40⟩,
  ⟨6, 7, game46, [0, 2, 1, 3, 5, 4, 9, 8], proof46⟩,
  ⟨7, 8, game45, [0, 3, 2, 1, 6, 9, 5, 4], proof45⟩,
  ⟨8, 7, game45, [0, 2, 3, 1, 9, 6, 4, 5], proof45⟩,
  ⟨9, 7, game40, [0, 2, 1, 3, 5, 4, 6, 8], proof40⟩] (by decide +kernel)

def game190 : Targets := [[0, 1, 2, 3], [1, 4, 5], [1, 6, 7], [2, 5, 8], [3, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof190 : Guarded game190 := Binary.certify game190 [
  ⟨0, 1, game4, [2, 5, 8, 3, 7], proof4⟩,
  ⟨1, 2, game27, [4, 5, 3, 8, 7, 6], proof27⟩,
  ⟨2, 1, game2, [3, 7, 8, 5], proof2⟩,
  ⟨3, 1, game2, [2, 5, 8, 7], proof2⟩,
  ⟨4, 1, game4, [2, 5, 8, 3, 7], proof4⟩,
  ⟨5, 1, game2, [3, 7, 8, 2], proof2⟩,
  ⟨6, 1, game4, [2, 5, 8, 3, 7], proof4⟩,
  ⟨7, 1, game2, [2, 5, 8, 3], proof2⟩,
  ⟨8, 1, game3, [2, 5, 3, 7], proof3⟩] (by decide +kernel)

def game191 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [2, 5, 7], [5, 8], [3, 6, 8]]
set_option maxHeartbeats 5000000 in
theorem proof191 : Guarded game191 := Binary.certify game191 [
  ⟨0, 5, game4, [1, 2, 3, 6, 8], proof4⟩,
  ⟨1, 5, game4, [0, 2, 3, 6, 8], proof4⟩,
  ⟨2, 5, game4, [0, 1, 3, 6, 8], proof4⟩,
  ⟨3, 5, game9, [6, 8, 0, 1, 2], proof9⟩,
  ⟨4, 5, game18, [0, 1, 2, 3, 6, 8], proof18⟩,
  ⟨5, 8, game16, [4, 6, 1, 0, 3, 2, 7], proof16⟩,
  ⟨6, 5, game14, [0, 1, 2, 3, 8], proof14⟩,
  ⟨7, 5, game18, [0, 1, 2, 3, 6, 8], proof18⟩,
  ⟨8, 5, game14, [0, 1, 2, 3, 6], proof14⟩] (by decide +kernel)

end Cube5.Pattern

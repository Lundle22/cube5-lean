import Cube5.TemplatePart6

namespace Cube5.Pattern

def game224 : Targets := [[0, 1, 2], [1, 3, 4, 5], [2, 5, 7], [4, 6, 7], [7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof224 : Guarded game224 := Binary.certify game224 [
  ⟨0, 7, game14, [3, 4, 5, 1, 2], proof14⟩,
  ⟨1, 7, game9, [0, 2, 3, 4, 5], proof9⟩,
  ⟨2, 7, game14, [3, 4, 5, 1, 0], proof14⟩,
  ⟨3, 7, game4, [0, 2, 1, 4, 5], proof4⟩,
  ⟨4, 7, game4, [0, 2, 1, 3, 5], proof4⟩,
  ⟨5, 7, game4, [0, 2, 1, 3, 4], proof4⟩,
  ⟨6, 7, game18, [3, 4, 5, 1, 0, 2], proof18⟩,
  ⟨7, 8, game55, [6, 4, 0, 1, 2, 3, 5], proof55⟩,
  ⟨8, 7, game18, [3, 4, 5, 1, 0, 2], proof18⟩] (by decide +kernel)

def game225 : Targets := [[0, 1, 2], [0, 3, 4, 5], [1, 6, 7], [3, 6, 8], [2, 5, 7, 9], [4, 8, 9], [5, 6, 10], [9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof225 : Guarded game225 := Binary.certify game225 [
  ⟨0, 10, game211, [1, 2, 6, 7, 3, 8, 4, 5, 9], proof211⟩,
  ⟨1, 6, game192, [3, 5, 4, 0, 7, 9, 2, 8, 10], proof192⟩,
  ⟨2, 9, game114, [4, 3, 5, 0, 8, 6, 10, 7, 1], proof114⟩,
  ⟨3, 6, game152, [1, 2, 0, 7, 9, 5, 8, 4, 10], proof152⟩,
  ⟨4, 9, game49, [2, 1, 0, 7, 6, 8, 3, 10, 5], proof49⟩,
  ⟨5, 10, game222, [1, 2, 0, 7, 6, 9, 3, 4, 8], proof222⟩,
  ⟨6, 10, game223, [1, 7, 8, 3, 2, 0, 9, 4, 5], proof223⟩,
  ⟨7, 6, game224, [1, 0, 2, 3, 4, 5, 8, 9, 10], proof224⟩,
  ⟨8, 9, game66, [2, 0, 1, 4, 5, 3, 7, 6, 10], proof66⟩,
  ⟨9, 10, game211, [8, 4, 6, 3, 1, 7, 2, 0, 5], proof211⟩,
  ⟨10, 9, game66, [2, 0, 1, 4, 3, 5, 7, 6, 8], proof66⟩] (by decide +kernel)

def game226 : Targets := [[0, 1, 2, 3], [1, 4, 5], [5, 7], [2, 6, 7], [1, 7, 8], [2, 5, 9], [3, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof226 : Guarded game226 := Binary.certify game226 [
  ⟨0, 1, game90, [3, 8, 9, 6, 7, 2, 5], proof90⟩,
  ⟨1, 5, game38, [0, 2, 3, 6, 7, 9, 8], proof38⟩,
  ⟨2, 5, game32, [6, 7, 0, 3, 1, 9, 8], proof32⟩,
  ⟨3, 5, game32, [9, 8, 0, 2, 1, 6, 7], proof32⟩,
  ⟨4, 1, game90, [3, 8, 9, 6, 7, 2, 5], proof90⟩,
  ⟨5, 7, game55, [4, 1, 8, 3, 9, 0, 2], proof55⟩,
  ⟨6, 2, game90, [3, 9, 8, 4, 5, 1, 7], proof90⟩,
  ⟨7, 5, game55, [6, 2, 9, 3, 8, 0, 1], proof55⟩,
  ⟨8, 5, game55, [9, 3, 6, 2, 7, 0, 1], proof55⟩,
  ⟨9, 5, game43, [6, 2, 7, 0, 3, 1, 8], proof43⟩] (by decide +kernel)

def game227 : Targets := [[0, 1, 2], [3, 4, 5], [6, 7], [4, 6, 8], [2, 5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof227 : Guarded game227 := Binary.certify game227 [
  ⟨0, 2, game6, [3, 5, 4, 7, 6, 8], proof6⟩,
  ⟨1, 2, game6, [3, 5, 4, 7, 6, 8], proof6⟩,
  ⟨2, 4, game27, [0, 1, 5, 8, 7, 6], proof27⟩,
  ⟨3, 4, game16, [0, 1, 2, 5, 8, 7, 6], proof16⟩,
  ⟨4, 6, game16, [0, 1, 2, 7, 8, 5, 3], proof16⟩,
  ⟨5, 4, game6, [0, 1, 2, 6, 7, 8], proof6⟩,
  ⟨6, 7, game87, [0, 1, 2, 3, 5, 4, 8], proof87⟩,
  ⟨7, 6, game8, [0, 1, 2, 3, 4, 5, 8], proof8⟩,
  ⟨8, 4, game6, [0, 1, 2, 6, 7, 5], proof6⟩] (by decide +kernel)

def game228 : Targets := [[0, 1], [2, 3, 4], [5, 6], [3, 5, 7], [4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof228 : Guarded game228 := Binary.certify game228 [
  ⟨0, 1, game83, [2, 3, 4, 5, 6, 7], proof83⟩,
  ⟨1, 0, game83, [2, 3, 4, 5, 6, 7], proof83⟩,
  ⟨2, 3, game27, [0, 1, 4, 7, 6, 5], proof27⟩,
  ⟨3, 5, game27, [0, 1, 6, 7, 4, 2], proof27⟩,
  ⟨4, 5, game29, [0, 1, 2, 3, 6, 7], proof29⟩,
  ⟨5, 6, game27, [0, 1, 2, 4, 3, 7], proof27⟩,
  ⟨6, 5, game27, [0, 1, 2, 3, 4, 7], proof27⟩,
  ⟨7, 5, game27, [0, 1, 2, 3, 4, 6], proof27⟩] (by decide +kernel)

def game229 : Targets := [[0, 1, 2], [3, 4, 5], [4, 7], [2, 5, 8], [6, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof229 : Guarded game229 := Binary.certify game229 [
  ⟨0, 2, game50, [3, 5, 4, 6, 8, 7], proof50⟩,
  ⟨1, 2, game50, [3, 5, 4, 6, 8, 7], proof50⟩,
  ⟨2, 4, game27, [0, 1, 6, 7, 8, 5], proof27⟩,
  ⟨3, 4, game8, [0, 1, 2, 6, 7, 8, 5], proof8⟩,
  ⟨4, 7, game6, [0, 1, 2, 3, 5, 8], proof6⟩,
  ⟨5, 4, game50, [0, 1, 2, 6, 7, 8], proof50⟩,
  ⟨6, 4, game6, [0, 1, 2, 7, 8, 5], proof6⟩,
  ⟨7, 4, game6, [0, 1, 2, 6, 8, 5], proof6⟩,
  ⟨8, 4, game27, [6, 7, 0, 1, 2, 5], proof27⟩] (by decide +kernel)

def game230 : Targets := [[0, 1, 2], [3, 4, 5], [6, 7, 8], [1, 3, 6, 9], [2, 8, 9], [1, 5, 10], [2, 4, 7, 10], [9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof230 : Guarded game230 := Binary.certify game230 [
  ⟨0, 1, game227, [3, 5, 4, 6, 8, 7, 9, 10, 2], proof227⟩,
  ⟨1, 9, game91, [6, 8, 7, 0, 2, 3, 5, 4, 10], proof91⟩,
  ⟨2, 9, game197, [6, 8, 7, 0, 1, 3, 4, 5, 10], proof197⟩,
  ⟨3, 1, game85, [5, 4, 6, 8, 7, 9, 10, 2], proof85⟩,
  ⟨4, 1, game228, [3, 5, 6, 7, 8, 10, 9, 2], proof228⟩,
  ⟨5, 1, game85, [3, 4, 6, 8, 7, 9, 10, 2], proof85⟩,
  ⟨6, 2, game228, [7, 8, 4, 3, 5, 9, 10, 1], proof228⟩,
  ⟨7, 2, game85, [8, 6, 4, 5, 3, 10, 9, 1], proof85⟩,
  ⟨8, 2, game85, [7, 6, 4, 5, 3, 10, 9, 1], proof85⟩,
  ⟨9, 10, game229, [4, 5, 3, 0, 2, 1, 7, 8, 6], proof229⟩,
  ⟨10, 9, game229, [6, 8, 7, 0, 1, 2, 3, 5, 4], proof229⟩] (by decide +kernel)

def game231 : Targets := [[0, 1, 2, 3], [3, 4, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof231 : Guarded game231 := Binary.certify game231 [
  ⟨0, 3, game0, [], proof0⟩,
  ⟨1, 3, game0, [], proof0⟩,
  ⟨2, 3, game0, [], proof0⟩,
  ⟨3, 0, game5, [4, 5, 6], proof5⟩,
  ⟨4, 3, game0, [], proof0⟩,
  ⟨5, 3, game0, [], proof0⟩,
  ⟨6, 3, game0, [], proof0⟩] (by decide +kernel)

def game232 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [3, 5, 8], [6, 8], [2, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof232 : Guarded game232 := Binary.certify game232 [
  ⟨0, 8, game18, [4, 5, 6, 1, 2, 3], proof18⟩,
  ⟨1, 8, game148, [0, 2, 3, 4, 5, 6], proof148⟩,
  ⟨2, 8, game18, [4, 5, 6, 1, 0, 3], proof18⟩,
  ⟨3, 8, game18, [4, 5, 6, 1, 0, 2], proof18⟩,
  ⟨4, 8, game18, [0, 2, 3, 1, 5, 6], proof18⟩,
  ⟨5, 8, game18, [0, 2, 3, 1, 4, 6], proof18⟩,
  ⟨6, 8, game18, [0, 2, 3, 1, 4, 5], proof18⟩,
  ⟨7, 8, game231, [0, 2, 3, 1, 4, 5, 6], proof231⟩,
  ⟨8, 6, game23, [0, 1, 2, 3, 7, 5], proof23⟩] (by decide +kernel)

def game233 : Targets := [[0, 1, 2, 3], [1, 4, 5], [3, 5, 6], [2, 6, 7], [1, 8], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof233 : Guarded game233 := Binary.certify game233 [
  ⟨0, 1, game21, [2, 6, 7, 3, 5, 8], proof21⟩,
  ⟨1, 8, game32, [4, 5, 0, 2, 3, 7, 6], proof32⟩,
  ⟨2, 1, game22, [3, 5, 6, 8, 7], proof22⟩,
  ⟨3, 1, game22, [2, 7, 6, 8, 5], proof22⟩,
  ⟨4, 1, game21, [2, 6, 7, 3, 5, 8], proof21⟩,
  ⟨5, 8, game55, [4, 1, 7, 2, 6, 0, 3], proof55⟩,
  ⟨6, 5, game23, [0, 3, 1, 2, 8, 7], proof23⟩,
  ⟨7, 5, game23, [0, 3, 1, 2, 8, 6], proof23⟩,
  ⟨8, 1, game22, [2, 6, 7, 3, 5], proof22⟩] (by decide +kernel)

def game234 : Targets := [[0, 1, 2, 3], [2, 6], [4, 5, 6], [3, 8], [2, 5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof234 : Guarded game234 := Binary.certify game234 [
  ⟨0, 2, game9, [3, 8, 4, 5, 6], proof9⟩,
  ⟨1, 2, game9, [3, 8, 4, 5, 6], proof9⟩,
  ⟨2, 6, game50, [0, 1, 3, 5, 7, 8], proof50⟩,
  ⟨3, 8, game50, [0, 1, 2, 4, 5, 6], proof50⟩,
  ⟨4, 2, game3, [3, 8, 5, 6], proof3⟩,
  ⟨5, 2, game3, [3, 8, 4, 6], proof3⟩,
  ⟨6, 2, game3, [3, 8, 4, 5], proof3⟩,
  ⟨7, 2, game9, [3, 8, 4, 5, 6], proof9⟩,
  ⟨8, 3, game22, [4, 5, 6, 7, 2], proof22⟩] (by decide +kernel)

def game235 : Targets := [[0, 1, 2, 3], [0, 4, 5, 6], [3, 6, 8], [1, 7, 8], [5, 9], [2, 4, 7, 9], [4, 8, 10], [3, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof235 : Guarded game235 := Binary.certify game235 [
  ⟨0, 3, game150, [1, 7, 8, 2, 4, 9, 10, 6, 5], proof150⟩,
  ⟨1, 3, game198, [0, 6, 4, 5, 2, 9, 7, 10, 8], proof198⟩,
  ⟨2, 3, game154, [0, 6, 4, 5, 1, 8, 7, 10, 9], proof154⟩,
  ⟨3, 9, game66, [2, 0, 1, 5, 4, 6, 7, 8, 10], proof66⟩,
  ⟨4, 8, game168, [6, 0, 5, 1, 2, 3, 7, 9, 10], proof168⟩,
  ⟨5, 9, game52, [2, 1, 0, 3, 7, 8, 10, 4, 6], proof52⟩,
  ⟨6, 3, game150, [1, 7, 8, 2, 4, 9, 10, 0, 5], proof150⟩,
  ⟨7, 8, game232, [1, 0, 3, 2, 6, 4, 5, 10, 9], proof232⟩,
  ⟨8, 9, game116, [7, 1, 10, 4, 2, 0, 3, 5, 6], proof116⟩,
  ⟨9, 5, game233, [0, 3, 2, 1, 6, 8, 7, 4, 10], proof233⟩,
  ⟨10, 3, game234, [0, 6, 4, 5, 1, 7, 8, 2, 9], proof234⟩] (by decide +kernel)

def game236 : Targets := [[0, 1, 2], [1, 3, 4], [2, 4, 5], [5, 6, 7], [5, 8, 9], [2, 7, 10], [1, 6, 8, 10], [4, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof236 : Guarded game236 := Binary.certify game236 [
  ⟨0, 1, game138, [6, 5, 7, 8, 9, 10, 2, 4], proof138⟩,
  ⟨1, 2, game84, [3, 4, 7, 5, 6, 9, 10, 8], proof84⟩,
  ⟨2, 4, game85, [0, 1, 9, 5, 8, 7, 10, 6], proof85⟩,
  ⟨3, 1, game138, [6, 5, 7, 8, 9, 10, 2, 4], proof138⟩,
  ⟨4, 2, game85, [3, 1, 7, 5, 6, 9, 10, 8], proof85⟩,
  ⟨5, 2, game85, [7, 6, 3, 4, 1, 9, 8, 10], proof85⟩,
  ⟨6, 2, game84, [7, 5, 3, 1, 4, 8, 9, 10], proof84⟩,
  ⟨7, 2, game78, [3, 4, 1, 5, 6, 9, 10, 8], proof78⟩,
  ⟨8, 2, game89, [7, 5, 6, 3, 1, 4, 9, 10], proof89⟩,
  ⟨9, 2, game77, [3, 4, 1, 7, 5, 6, 10, 8], proof77⟩,
  ⟨10, 2, game89, [3, 4, 1, 7, 6, 5, 9, 8], proof89⟩] (by decide +kernel)

def game237 : Targets := [[0, 1, 2], [3, 4, 5], [1, 4, 6], [2, 5, 7], [6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof237 : Guarded game237 := Binary.certify game237 [
  ⟨0, 1, game6, [3, 4, 5, 6, 7, 2], proof6⟩,
  ⟨1, 6, game6, [3, 4, 5, 0, 2, 7], proof6⟩,
  ⟨2, 6, game27, [0, 1, 3, 4, 5, 7], proof27⟩,
  ⟨3, 4, game6, [0, 1, 2, 6, 7, 5], proof6⟩,
  ⟨4, 6, game6, [0, 1, 2, 3, 5, 7], proof6⟩,
  ⟨5, 6, game27, [3, 4, 0, 1, 2, 7], proof27⟩,
  ⟨6, 7, game50, [0, 2, 1, 3, 5, 4], proof50⟩,
  ⟨7, 6, game50, [0, 1, 2, 3, 4, 5], proof50⟩] (by decide +kernel)

def game238 : Targets := [[0, 1, 2], [3, 4], [5, 6], [1, 3, 5, 7], [2, 4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof238 : Guarded game238 := Binary.certify game238 [
  ⟨0, 1, game23, [2, 7, 4, 6, 3, 5], proof23⟩,
  ⟨1, 3, game23, [4, 7, 2, 6, 0, 5], proof23⟩,
  ⟨2, 3, game27, [0, 1, 4, 7, 6, 5], proof27⟩,
  ⟨3, 4, game6, [0, 2, 1, 6, 5, 7], proof6⟩,
  ⟨4, 3, game6, [0, 1, 2, 5, 6, 7], proof6⟩,
  ⟨5, 6, game6, [0, 2, 1, 4, 3, 7], proof6⟩,
  ⟨6, 5, game6, [0, 1, 2, 3, 4, 7], proof6⟩,
  ⟨7, 3, game6, [0, 1, 2, 5, 6, 4], proof6⟩] (by decide +kernel)

def game239 : Targets := [[0, 1, 2], [3, 4, 5], [6, 7, 8], [2, 5, 9], [1, 3, 6, 9], [1, 4, 7, 10], [2, 8, 10], [9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof239 : Guarded game239 := Binary.certify game239 [
  ⟨0, 1, game88, [3, 4, 5, 6, 7, 8, 9, 10, 2], proof88⟩,
  ⟨1, 2, game237, [5, 3, 4, 8, 6, 7, 9, 10], proof237⟩,
  ⟨2, 9, game91, [3, 5, 4, 0, 1, 6, 8, 7, 10], proof91⟩,
  ⟨3, 2, game85, [5, 4, 8, 6, 7, 9, 10, 1], proof85⟩,
  ⟨4, 2, game85, [5, 3, 8, 7, 6, 10, 9, 1], proof85⟩,
  ⟨5, 2, game238, [8, 6, 7, 3, 4, 9, 10, 1], proof238⟩,
  ⟨6, 2, game85, [8, 7, 5, 3, 4, 9, 10, 1], proof85⟩,
  ⟨7, 2, game85, [8, 6, 5, 4, 3, 10, 9, 1], proof85⟩,
  ⟨8, 2, game238, [5, 3, 4, 6, 7, 9, 10, 1], proof238⟩,
  ⟨9, 10, game229, [7, 8, 6, 0, 2, 1, 4, 5, 3], proof229⟩,
  ⟨10, 9, game229, [3, 5, 4, 0, 2, 1, 6, 8, 7], proof229⟩] (by decide +kernel)

def game240 : Targets := [[0, 1, 2], [2, 3, 4], [5, 6, 7], [6, 8], [2, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof240 : Guarded game240 := Binary.certify game240 [
  ⟨0, 2, game2, [5, 7, 6, 8], proof2⟩,
  ⟨1, 2, game2, [5, 7, 6, 8], proof2⟩,
  ⟨2, 6, game29, [0, 1, 3, 4, 7, 8], proof29⟩,
  ⟨3, 2, game2, [5, 7, 6, 8], proof2⟩,
  ⟨4, 2, game2, [5, 7, 6, 8], proof2⟩,
  ⟨5, 6, game199, [0, 1, 2, 3, 4, 7, 8], proof199⟩,
  ⟨6, 8, game11, [5, 7, 0, 1, 2, 3, 4], proof11⟩,
  ⟨7, 6, game74, [0, 1, 2, 3, 4, 8], proof74⟩,
  ⟨8, 6, game74, [0, 1, 2, 3, 4, 7], proof74⟩] (by decide +kernel)

def game241 : Targets := [[0, 1, 2], [1, 3, 4], [4, 5, 6], [4, 7], [2, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof241 : Guarded game241 := Binary.certify game241 [
  ⟨0, 4, game2, [6, 7, 2, 1], proof2⟩,
  ⟨1, 4, game2, [6, 7, 2, 0], proof2⟩,
  ⟨2, 4, game3, [0, 1, 6, 7], proof3⟩,
  ⟨3, 4, game4, [0, 1, 2, 6, 7], proof4⟩,
  ⟨4, 7, game27, [5, 6, 0, 2, 1, 3], proof27⟩,
  ⟨5, 4, game4, [0, 1, 2, 6, 7], proof4⟩,
  ⟨6, 4, game2, [0, 1, 2, 7], proof2⟩,
  ⟨7, 4, game2, [0, 1, 2, 6], proof2⟩] (by decide +kernel)

def game242 : Targets := [[0, 1, 2, 3], [3, 5], [4, 5, 6], [3, 6, 7], [1, 7, 8], [2, 5, 8, 9], [2, 6, 10], [7, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof242 : Guarded game242 := Binary.certify game242 [
  ⟨0, 2, game240, [1, 8, 7, 9, 10, 4, 5, 6, 3], proof240⟩,
  ⟨1, 3, game78, [4, 6, 5, 7, 8, 10, 2, 9], proof78⟩,
  ⟨2, 3, game89, [4, 6, 5, 1, 8, 7, 10, 9], proof89⟩,
  ⟨3, 5, game241, [0, 1, 2, 8, 7, 9, 10, 6], proof241⟩,
  ⟨4, 3, game78, [1, 7, 8, 6, 5, 10, 9, 2], proof78⟩,
  ⟨5, 3, game84, [4, 6, 1, 7, 8, 10, 2, 9], proof84⟩,
  ⟨6, 3, game85, [4, 5, 1, 7, 8, 10, 2, 9], proof85⟩,
  ⟨7, 3, game85, [1, 8, 4, 6, 5, 10, 9, 2], proof85⟩,
  ⟨8, 3, game84, [1, 7, 4, 5, 6, 9, 10, 2], proof84⟩,
  ⟨9, 3, game89, [1, 7, 8, 4, 5, 6, 10, 2], proof89⟩,
  ⟨10, 3, game77, [1, 7, 8, 4, 6, 5, 9, 2], proof77⟩] (by decide +kernel)

def game243 : Targets := [[0, 1], [2, 3], [4, 5, 6], [6, 8], [3, 5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof243 : Guarded game243 := Binary.certify game243 [
  ⟨0, 1, game55, [2, 3, 4, 5, 6, 7, 8], proof55⟩,
  ⟨1, 0, game55, [2, 3, 4, 5, 6, 7, 8], proof55⟩,
  ⟨2, 3, game27, [0, 1, 4, 5, 6, 8], proof27⟩,
  ⟨3, 2, game206, [0, 1, 4, 5, 6, 7, 8], proof206⟩,
  ⟨4, 5, game29, [0, 1, 2, 3, 6, 8], proof29⟩,
  ⟨5, 6, game27, [0, 1, 7, 8, 3, 2], proof27⟩,
  ⟨6, 8, game29, [0, 1, 2, 3, 4, 5], proof29⟩,
  ⟨7, 3, game27, [0, 1, 4, 5, 6, 8], proof27⟩,
  ⟨8, 6, game27, [0, 1, 5, 7, 3, 2], proof27⟩] (by decide +kernel)

def game244 : Targets := [[0, 1, 2], [3, 4, 5], [2, 6, 7], [2, 5, 8], [4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof244 : Guarded game244 := Binary.certify game244 [
  ⟨0, 2, game4, [3, 5, 4, 7, 8], proof4⟩,
  ⟨1, 2, game4, [3, 5, 4, 7, 8], proof4⟩,
  ⟨2, 4, game29, [0, 1, 5, 8, 6, 7], proof29⟩,
  ⟨3, 2, game2, [7, 8, 4, 5], proof2⟩,
  ⟨4, 2, game3, [3, 5, 7, 8], proof3⟩,
  ⟨5, 2, game2, [7, 8, 4, 3], proof2⟩,
  ⟨6, 2, game4, [3, 5, 4, 7, 8], proof4⟩,
  ⟨7, 2, game2, [3, 5, 4, 8], proof2⟩,
  ⟨8, 2, game2, [3, 5, 4, 7], proof2⟩] (by decide +kernel)

def game245 : Targets := [[0, 1, 2], [3, 4], [2, 4, 7], [5, 6, 7], [2, 6, 8]]
set_option maxHeartbeats 5000000 in
theorem proof245 : Guarded game245 := Binary.certify game245 [
  ⟨0, 2, game9, [3, 4, 5, 6, 7], proof9⟩,
  ⟨1, 2, game9, [3, 4, 5, 6, 7], proof9⟩,
  ⟨2, 4, game27, [0, 1, 5, 7, 6, 8], proof27⟩,
  ⟨3, 4, game8, [0, 1, 2, 5, 7, 6, 8], proof8⟩,
  ⟨4, 3, game57, [0, 1, 2, 5, 6, 7, 8], proof57⟩,
  ⟨5, 2, game3, [3, 4, 6, 7], proof3⟩,
  ⟨6, 2, game3, [3, 4, 5, 7], proof3⟩,
  ⟨7, 2, game3, [3, 4, 5, 6], proof3⟩,
  ⟨8, 2, game9, [3, 4, 5, 6, 7], proof9⟩] (by decide +kernel)

def game246 : Targets := [[0, 1, 2, 3], [1, 4, 5], [3, 5, 6], [5, 7], [2, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof246 : Guarded game246 := Binary.certify game246 [
  ⟨0, 5, game4, [1, 3, 2, 6, 7], proof4⟩,
  ⟨1, 5, game4, [0, 3, 2, 6, 7], proof4⟩,
  ⟨2, 5, game9, [6, 7, 0, 1, 3], proof9⟩,
  ⟨3, 5, game4, [0, 1, 2, 6, 7], proof4⟩,
  ⟨4, 5, game18, [0, 1, 3, 2, 6, 7], proof18⟩,
  ⟨5, 7, game23, [0, 2, 1, 3, 4, 6], proof23⟩,
  ⟨6, 5, game14, [0, 1, 3, 2, 7], proof14⟩,
  ⟨7, 5, game14, [0, 1, 3, 2, 6], proof14⟩] (by decide +kernel)

def game247 : Targets := [[0, 1, 2], [1, 3, 4, 5], [2, 6, 7], [3, 6, 8], [1, 7, 8, 9], [2, 5, 10], [8, 10], [4, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof247 : Guarded game247 := Binary.certify game247 [
  ⟨0, 1, game98, [4, 9, 10, 7, 6, 2, 3, 8, 5], proof98⟩,
  ⟨1, 2, game241, [5, 3, 4, 6, 8, 7, 9, 10], proof241⟩,
  ⟨2, 8, game243, [6, 7, 0, 1, 9, 4, 10, 3, 5], proof243⟩,
  ⟨3, 8, game244, [6, 7, 2, 9, 4, 10, 0, 1, 5], proof244⟩,
  ⟨4, 8, game245, [6, 7, 2, 9, 10, 3, 1, 5, 0], proof245⟩,
  ⟨5, 2, game176, [7, 8, 1, 9, 6, 3, 4, 10], proof176⟩,
  ⟨6, 8, game224, [9, 4, 10, 3, 1, 5, 0, 2, 7], proof224⟩,
  ⟨7, 2, game246, [5, 3, 4, 1, 6, 8, 9, 10], proof246⟩,
  ⟨8, 10, game200, [4, 5, 1, 3, 0, 2, 9, 7, 6], proof200⟩,
  ⟨9, 8, game99, [6, 7, 2, 3, 1, 4, 5, 0, 10], proof99⟩,
  ⟨10, 8, game79, [6, 7, 2, 9, 4, 3, 1, 5, 0], proof79⟩] (by decide +kernel)

def game248 : Targets := [[0, 1, 2, 3], [3, 7], [4, 5, 6, 7], [1, 4, 8], [2, 5, 8], [3, 4, 9], [2, 6, 9]]
set_option maxHeartbeats 5000000 in
theorem proof248 : Guarded game248 := Binary.certify game248 [
  ⟨0, 2, game160, [5, 6, 4, 7, 1, 8, 9, 3], proof160⟩,
  ⟨1, 3, game43, [9, 6, 2, 7, 4, 5, 8], proof43⟩,
  ⟨2, 3, game55, [9, 6, 1, 4, 8, 7, 5], proof55⟩,
  ⟨3, 7, game178, [6, 2, 9, 0, 1, 5, 8, 4], proof178⟩,
  ⟨4, 3, game32, [1, 8, 7, 6, 5, 9, 2], proof32⟩,
  ⟨5, 2, game174, [1, 8, 4, 6, 7, 9, 3], proof174⟩,
  ⟨6, 2, game174, [1, 8, 4, 5, 7, 9, 3], proof174⟩,
  ⟨7, 3, game56, [1, 4, 8, 9, 6, 2, 5], proof56⟩,
  ⟨8, 3, game55, [1, 4, 9, 6, 2, 7, 5], proof55⟩,
  ⟨9, 3, game43, [1, 4, 8, 7, 6, 5, 2], proof43⟩] (by decide +kernel)

def game249 : Targets := [[0, 1, 2], [2, 5], [1, 3, 4, 5], [4, 6, 7], [4, 8, 9], [1, 7, 10], [2, 6, 8, 10], [5, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof249 : Guarded game249 := Binary.certify game249 [
  ⟨0, 1, game78, [7, 4, 6, 5, 2, 9, 8, 10], proof78⟩,
  ⟨1, 2, game178, [6, 4, 7, 3, 5, 8, 9, 10], proof178⟩,
  ⟨2, 5, game84, [0, 1, 9, 4, 8, 7, 10, 6], proof84⟩,
  ⟨3, 1, game78, [7, 4, 6, 5, 2, 9, 8, 10], proof78⟩,
  ⟨4, 5, game85, [9, 8, 0, 1, 2, 7, 6, 10], proof85⟩,
  ⟨5, 2, game178, [8, 4, 9, 3, 1, 6, 7, 10], proof178⟩,
  ⟨6, 2, game176, [3, 4, 5, 1, 8, 9, 10, 7], proof176⟩,
  ⟨7, 5, game77, [0, 1, 2, 9, 4, 8, 10, 6], proof77⟩,
  ⟨8, 2, game176, [3, 4, 1, 5, 6, 7, 10, 9], proof176⟩,
  ⟨9, 5, game78, [0, 1, 2, 4, 8, 7, 10, 6], proof78⟩,
  ⟨10, 5, game89, [0, 1, 2, 9, 8, 4, 7, 6], proof89⟩] (by decide +kernel)

def game250 : Targets := [[0, 1, 2], [3, 4, 5], [2, 5, 7], [1, 4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof250 : Guarded game250 := Binary.certify game250 [
  ⟨0, 1, game4, [2, 7, 5, 3, 4], proof4⟩,
  ⟨1, 2, game4, [3, 5, 4, 6, 7], proof4⟩,
  ⟨2, 1, game2, [3, 4, 5, 7], proof2⟩,
  ⟨3, 1, game2, [2, 7, 5, 4], proof2⟩,
  ⟨4, 1, game2, [2, 7, 5, 3], proof2⟩,
  ⟨5, 1, game3, [2, 7, 3, 4], proof3⟩,
  ⟨6, 1, game4, [2, 7, 5, 3, 4], proof4⟩,
  ⟨7, 1, game2, [3, 4, 5, 2], proof2⟩] (by decide +kernel)

def game251 : Targets := [[0, 1], [2, 3, 4], [4, 5, 6], [4, 7]]
set_option maxHeartbeats 5000000 in
theorem proof251 : Guarded game251 := Binary.certify game251 [
  ⟨0, 1, game74, [2, 3, 4, 5, 6, 7], proof74⟩,
  ⟨1, 0, game74, [2, 3, 4, 5, 6, 7], proof74⟩,
  ⟨2, 4, game1, [0, 1], proof1⟩,
  ⟨3, 4, game1, [0, 1], proof1⟩,
  ⟨4, 7, game29, [0, 1, 2, 3, 5, 6], proof29⟩,
  ⟨5, 4, game1, [0, 1], proof1⟩,
  ⟨6, 4, game1, [0, 1], proof1⟩,
  ⟨7, 4, game1, [0, 1], proof1⟩] (by decide +kernel)

def game252 : Targets := [[0, 1, 2], [3, 4, 5], [5, 7], [1, 4, 6, 7], [2, 6, 8], [2, 5, 9], [7, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof252 : Guarded game252 := Binary.certify game252 [
  ⟨0, 2, game162, [1, 6, 7, 4, 8, 9, 3, 5], proof162⟩,
  ⟨1, 2, game57, [8, 9, 7, 3, 4, 5, 6], proof57⟩,
  ⟨2, 5, game55, [0, 1, 9, 7, 8, 4, 6], proof55⟩,
  ⟨3, 5, game250, [0, 1, 2, 9, 7, 8, 4, 6], proof250⟩,
  ⟨4, 5, game56, [0, 1, 2, 9, 7, 8, 6], proof56⟩,
  ⟨5, 7, game251, [3, 4, 0, 1, 2, 6, 8, 9], proof251⟩,
  ⟨6, 2, game57, [8, 9, 7, 3, 4, 5, 1], proof57⟩,
  ⟨7, 5, game32, [9, 8, 0, 1, 2, 4, 6], proof32⟩,
  ⟨8, 5, game55, [9, 7, 0, 1, 2, 4, 6], proof55⟩,
  ⟨9, 5, game43, [0, 1, 2, 4, 7, 6, 8], proof43⟩] (by decide +kernel)

def game253 : Targets := [[0, 1], [2, 3, 4], [2, 5, 6], [3, 7, 8], [1, 4, 9], [0, 5, 7, 9], [6, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof253 : Guarded game253 := Binary.certify game253 [
  ⟨0, 1, game76, [4, 2, 3, 5, 6, 7, 8, 9], proof76⟩,
  ⟨1, 0, game237, [5, 2, 6, 7, 3, 8, 4, 9], proof237⟩,
  ⟨2, 9, game30, [0, 1, 5, 6, 7, 8, 3, 4], proof30⟩,
  ⟨3, 9, game30, [0, 1, 7, 8, 5, 6, 2, 4], proof30⟩,
  ⟨4, 9, game53, [0, 1, 5, 6, 2, 7, 8, 3], proof53⟩,
  ⟨5, 9, game31, [0, 1, 7, 8, 3, 6, 2, 4], proof31⟩,
  ⟨6, 9, game31, [0, 1, 7, 8, 3, 5, 2, 4], proof31⟩,
  ⟨7, 9, game31, [0, 1, 5, 6, 2, 8, 3, 4], proof31⟩,
  ⟨8, 9, game31, [0, 1, 5, 6, 2, 7, 3, 4], proof31⟩,
  ⟨9, 1, game237, [0, 5, 7, 4, 2, 3, 6, 8], proof237⟩] (by decide +kernel)

def game254 : Targets := [[0, 1, 2], [2, 3, 4, 5], [2, 6, 7], [4, 8], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof254 : Guarded game254 := Binary.certify game254 [
  ⟨0, 2, game2, [5, 7, 8, 4], proof2⟩,
  ⟨1, 2, game2, [5, 7, 8, 4], proof2⟩,
  ⟨2, 4, game27, [0, 1, 5, 8, 7, 6], proof27⟩,
  ⟨3, 2, game2, [5, 7, 8, 4], proof2⟩,
  ⟨4, 8, game199, [0, 1, 2, 3, 5, 6, 7], proof199⟩,
  ⟨5, 4, game6, [0, 1, 2, 8, 7, 6], proof6⟩,
  ⟨6, 2, game2, [5, 7, 8, 4], proof2⟩,
  ⟨7, 4, game27, [5, 8, 0, 1, 2, 6], proof27⟩,
  ⟨8, 4, game6, [0, 1, 2, 5, 7, 6], proof6⟩] (by decide +kernel)

def game255 : Targets := [[0, 1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7], [3, 8], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof255 : Guarded game255 := Binary.certify game255 [
  ⟨0, 3, game199, [1, 4, 5, 2, 6, 7, 8], proof199⟩,
  ⟨1, 3, game74, [2, 6, 5, 7, 8, 4], proof74⟩,
  ⟨2, 3, game74, [1, 4, 5, 7, 8, 6], proof74⟩,
  ⟨3, 8, game32, [7, 6, 0, 1, 2, 4, 5], proof32⟩,
  ⟨4, 3, game74, [2, 6, 5, 7, 8, 1], proof74⟩,
  ⟨5, 3, game29, [1, 4, 2, 6, 7, 8], proof29⟩,
  ⟨6, 3, game74, [1, 4, 5, 7, 8, 2], proof74⟩,
  ⟨7, 3, game74, [1, 4, 5, 2, 6, 8], proof74⟩,
  ⟨8, 3, game74, [1, 4, 5, 2, 6, 7], proof74⟩] (by decide +kernel)

end Cube5.Pattern

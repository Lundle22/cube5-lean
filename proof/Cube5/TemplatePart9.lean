import Cube5.TemplatePart8

namespace Cube5.Pattern

def game288 : Targets := [[0, 1, 2], [3, 4, 5], [2, 5, 6], [2, 7], [4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof288 : Guarded game288 := Binary.certify game288 [
  ⟨0, 2, game4, [3, 5, 4, 6, 7], proof4⟩,
  ⟨1, 2, game4, [3, 5, 4, 6, 7], proof4⟩,
  ⟨2, 7, game27, [0, 1, 3, 4, 5, 6], proof27⟩,
  ⟨3, 2, game2, [6, 7, 4, 5], proof2⟩,
  ⟨4, 2, game3, [3, 5, 6, 7], proof3⟩,
  ⟨5, 2, game2, [6, 7, 4, 3], proof2⟩,
  ⟨6, 2, game2, [3, 5, 4, 7], proof2⟩,
  ⟨7, 2, game2, [3, 5, 4, 6], proof2⟩] (by decide +kernel)

def game289 : Targets := [[0, 1, 2], [1, 3, 4], [5, 6, 7], [2, 3, 6, 8], [4, 7, 9], [5, 8, 9], [2, 7, 10], [4, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof289 : Guarded game289 := Binary.certify game289 [
  ⟨0, 2, game244, [1, 3, 4, 6, 5, 7, 10, 8, 9], proof244⟩,
  ⟨1, 4, game152, [9, 8, 5, 3, 2, 6, 10, 7, 0], proof152⟩,
  ⟨2, 4, game286, [0, 1, 10, 7, 3, 8, 6, 9, 5], proof286⟩,
  ⟨3, 4, game244, [0, 1, 2, 9, 5, 8, 10, 7, 6], proof244⟩,
  ⟨4, 7, game207, [5, 9, 8, 0, 2, 1, 6, 3, 10], proof207⟩,
  ⟨5, 4, game258, [0, 1, 2, 9, 8, 3, 6, 10, 7], proof258⟩,
  ⟨6, 2, game75, [1, 3, 4, 10, 8, 5, 7, 9], proof75⟩,
  ⟨7, 4, game207, [0, 1, 2, 9, 8, 5, 3, 6, 10], proof207⟩,
  ⟨8, 4, game287, [0, 1, 2, 9, 5, 3, 6, 10, 7], proof287⟩,
  ⟨9, 4, game254, [0, 1, 2, 3, 8, 6, 10, 7, 5], proof254⟩,
  ⟨10, 2, game288, [1, 3, 4, 6, 5, 7, 9, 8], proof288⟩] (by decide +kernel)

def game290 : Targets := [[0, 1, 2], [3, 4, 5], [3, 6, 7], [1, 4, 8], [2, 5, 7, 8], [2, 9], [6, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof290 : Guarded game290 := Binary.certify game290 [
  ⟨0, 2, game36, [1, 4, 8, 5, 3, 9, 6, 7], proof36⟩,
  ⟨1, 2, game38, [7, 3, 6, 5, 4, 9, 8], proof38⟩,
  ⟨2, 9, game84, [0, 1, 6, 3, 7, 4, 8, 5], proof84⟩,
  ⟨3, 8, game30, [4, 5, 6, 7, 0, 1, 2, 9], proof30⟩,
  ⟨4, 8, game28, [0, 1, 2, 6, 7, 3, 9, 5], proof28⟩,
  ⟨5, 2, game38, [9, 6, 8, 7, 3, 1, 4], proof38⟩,
  ⟨6, 8, game28, [0, 1, 2, 4, 5, 3, 9, 7], proof28⟩,
  ⟨7, 2, game38, [1, 4, 8, 5, 3, 9, 6], proof38⟩,
  ⟨8, 9, game89, [0, 1, 2, 6, 7, 3, 4, 5], proof89⟩,
  ⟨9, 2, game38, [5, 3, 4, 7, 6, 1, 8], proof38⟩] (by decide +kernel)

def game291 : Targets := [[0, 1, 2, 3], [2, 4, 5], [6, 7], [3, 6, 8], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof291 : Guarded game291 := Binary.certify game291 [
  ⟨0, 2, game22, [3, 8, 6, 5, 7], proof22⟩,
  ⟨1, 2, game22, [3, 8, 6, 5, 7], proof22⟩,
  ⟨2, 5, game6, [0, 1, 3, 7, 6, 8], proof6⟩,
  ⟨3, 6, game8, [0, 1, 2, 7, 8, 5, 4], proof8⟩,
  ⟨4, 2, game22, [3, 8, 6, 5, 7], proof22⟩,
  ⟨5, 6, game274, [7, 8, 0, 1, 3, 2, 4], proof274⟩,
  ⟨6, 7, game16, [4, 5, 2, 0, 1, 3, 8], proof16⟩,
  ⟨7, 6, game272, [0, 1, 3, 2, 8, 5, 4], proof272⟩,
  ⟨8, 6, game272, [0, 1, 3, 2, 7, 5, 4], proof272⟩] (by decide +kernel)

def game292 : Targets := [[0, 1, 2], [3, 4, 5], [1, 4, 6, 7], [2, 8], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof292 : Guarded game292 := Binary.certify game292 [
  ⟨0, 1, game6, [3, 4, 5, 2, 8, 7], proof6⟩,
  ⟨1, 2, game21, [3, 4, 5, 6, 7, 8], proof21⟩,
  ⟨2, 8, game16, [3, 5, 4, 6, 7, 1, 0], proof16⟩,
  ⟨3, 2, game24, [1, 6, 7, 4, 8, 5], proof24⟩,
  ⟨4, 2, game6, [1, 6, 7, 3, 5, 8], proof6⟩,
  ⟨5, 2, game23, [1, 6, 4, 7, 3, 8], proof23⟩,
  ⟨6, 1, game6, [3, 4, 5, 2, 8, 7], proof6⟩,
  ⟨7, 2, game6, [1, 6, 4, 8, 5, 3], proof6⟩,
  ⟨8, 2, game24, [1, 6, 4, 7, 3, 5], proof24⟩] (by decide +kernel)

def game293 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [2, 7], [3, 5, 8], [6, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof293 : Guarded game293 := Binary.certify game293 [
  ⟨0, 1, game6, [3, 5, 8, 2, 7, 6], proof6⟩,
  ⟨1, 2, game21, [3, 5, 8, 4, 6, 7], proof21⟩,
  ⟨2, 7, game42, [4, 6, 1, 5, 0, 3, 8], proof42⟩,
  ⟨3, 2, game24, [1, 4, 6, 5, 7, 8], proof24⟩,
  ⟨4, 1, game6, [3, 5, 8, 2, 7, 6], proof6⟩,
  ⟨5, 2, game6, [1, 4, 6, 3, 8, 7], proof6⟩,
  ⟨6, 2, game6, [1, 4, 5, 7, 8, 3], proof6⟩,
  ⟨7, 2, game24, [1, 4, 5, 6, 3, 8], proof24⟩,
  ⟨8, 2, game23, [1, 4, 5, 6, 3, 7], proof23⟩] (by decide +kernel)

def game294 : Targets := [[0, 1], [1, 2, 3, 4], [3, 5, 6, 7], [6, 8], [4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof294 : Guarded game294 := Binary.certify game294 [
  ⟨0, 1, game24, [3, 5, 7, 6, 4, 8], proof24⟩,
  ⟨1, 0, game43, [2, 3, 4, 5, 6, 7, 8], proof43⟩,
  ⟨2, 1, game24, [3, 5, 7, 6, 4, 8], proof24⟩,
  ⟨3, 1, game22, [4, 7, 8, 5, 6], proof22⟩,
  ⟨4, 6, game27, [7, 8, 2, 3, 1, 0], proof27⟩,
  ⟨5, 1, game22, [3, 7, 6, 4, 8], proof22⟩,
  ⟨6, 8, game16, [5, 7, 3, 2, 4, 1, 0], proof16⟩,
  ⟨7, 4, game27, [0, 1, 3, 5, 6, 8], proof27⟩,
  ⟨8, 6, game23, [2, 3, 1, 4, 0, 7], proof23⟩] (by decide +kernel)

def game295 : Targets := [[0, 1, 2], [1, 3, 4, 5], [2, 7], [5, 8], [4, 6, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof295 : Guarded game295 := Binary.certify game295 [
  ⟨0, 1, game23, [4, 6, 7, 8, 2, 5], proof23⟩,
  ⟨1, 2, game24, [6, 7, 4, 8, 3, 5], proof24⟩,
  ⟨2, 7, game23, [3, 4, 1, 5, 0, 8], proof23⟩,
  ⟨3, 1, game23, [4, 6, 7, 8, 2, 5], proof23⟩,
  ⟨4, 2, game50, [1, 3, 5, 6, 7, 8], proof50⟩,
  ⟨5, 8, game6, [3, 4, 1, 7, 2, 0], proof6⟩,
  ⟨6, 2, game24, [1, 3, 4, 5, 7, 8], proof24⟩,
  ⟨7, 2, game24, [1, 3, 4, 5, 6, 8], proof24⟩,
  ⟨8, 5, game50, [0, 1, 2, 4, 6, 7], proof50⟩] (by decide +kernel)

def game296 : Targets := [[0, 1, 2, 3], [4, 5, 6], [1, 4, 7, 8], [2, 5, 9], [3, 8, 9], [3, 6, 10], [2, 7, 10], [9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof296 : Guarded game296 := Binary.certify game296 [
  ⟨0, 2, game291, [1, 7, 4, 8, 5, 6, 9, 10, 3], proof291⟩,
  ⟨1, 2, game108, [5, 4, 6, 7, 8, 10, 9, 3], proof108⟩,
  ⟨2, 9, game51, [0, 1, 3, 5, 4, 6, 8, 7, 10], proof51⟩,
  ⟨3, 9, game292, [5, 4, 6, 0, 1, 2, 8, 7, 10], proof292⟩,
  ⟨4, 9, game44, [5, 6, 8, 1, 7, 0, 3, 2, 10], proof44⟩,
  ⟨5, 9, game293, [8, 1, 4, 7, 0, 2, 3, 6, 10], proof293⟩,
  ⟨6, 9, game294, [5, 4, 8, 1, 7, 0, 3, 2, 10], proof294⟩,
  ⟨7, 2, game108, [1, 4, 8, 5, 6, 9, 10, 3], proof108⟩,
  ⟨8, 3, game108, [1, 4, 7, 6, 5, 10, 9, 2], proof108⟩,
  ⟨9, 10, game295, [6, 4, 5, 7, 1, 8, 0, 2, 3], proof295⟩,
  ⟨10, 9, game295, [5, 4, 6, 8, 1, 7, 0, 3, 2], proof295⟩] (by decide +kernel)

def game297 : Targets := [[0, 1, 2], [3, 4, 5], [2, 4, 6, 7], [2, 8], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof297 : Guarded game297 := Binary.certify game297 [
  ⟨0, 2, game4, [3, 4, 5, 7, 8], proof4⟩,
  ⟨1, 2, game4, [3, 4, 5, 7, 8], proof4⟩,
  ⟨2, 8, game11, [0, 1, 3, 5, 4, 6, 7], proof11⟩,
  ⟨3, 2, game2, [7, 8, 5, 4], proof2⟩,
  ⟨4, 2, game2, [7, 8, 5, 3], proof2⟩,
  ⟨5, 2, game3, [3, 4, 7, 8], proof3⟩,
  ⟨6, 2, game4, [3, 4, 5, 7, 8], proof4⟩,
  ⟨7, 2, game2, [3, 4, 5, 8], proof2⟩,
  ⟨8, 2, game2, [3, 4, 5, 7], proof2⟩] (by decide +kernel)

def game298 : Targets := [[0, 1, 2], [3, 4, 5], [1, 6, 7], [2, 5, 6, 8], [7, 9], [4, 8, 9], [5, 7, 10], [2, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof298 : Guarded game298 := Binary.certify game298 [
  ⟨0, 2, game98, [1, 6, 7, 3, 4, 5, 8, 9, 10], proof98⟩,
  ⟨1, 7, game152, [3, 5, 4, 6, 2, 8, 10, 9, 0], proof152⟩,
  ⟨2, 7, game286, [0, 1, 10, 9, 3, 5, 4, 6, 8], proof286⟩,
  ⟨3, 5, game98, [4, 8, 9, 0, 1, 2, 6, 7, 10], proof98⟩,
  ⟨4, 7, game258, [0, 1, 2, 3, 5, 6, 8, 10, 9], proof258⟩,
  ⟨5, 7, game287, [0, 1, 2, 3, 4, 6, 8, 10, 9], proof287⟩,
  ⟨6, 7, game244, [0, 1, 2, 3, 4, 5, 10, 9, 8], proof244⟩,
  ⟨7, 9, game207, [3, 4, 5, 0, 2, 1, 8, 6, 10], proof207⟩,
  ⟨8, 7, game103, [0, 1, 2, 3, 5, 4, 6, 10, 9], proof103⟩,
  ⟨9, 7, game207, [0, 1, 2, 3, 5, 4, 6, 8, 10], proof207⟩,
  ⟨10, 7, game297, [0, 1, 2, 3, 5, 4, 6, 8, 9], proof297⟩] (by decide +kernel)

def game299 : Targets := [[0, 1, 2, 3], [3, 6], [1, 4, 5, 6], [1, 7, 8], [2, 4, 9], [5, 7, 9], [3, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof299 : Guarded game299 := Binary.certify game299 [
  ⟨0, 1, game159, [2, 4, 9, 5, 7, 6, 3, 8], proof159⟩,
  ⟨1, 3, game32, [8, 7, 2, 4, 9, 6, 5], proof32⟩,
  ⟨2, 3, game43, [8, 1, 7, 6, 4, 5, 9], proof43⟩,
  ⟨3, 6, game241, [0, 2, 1, 4, 9, 5, 7, 8], proof241⟩,
  ⟨4, 3, game32, [2, 9, 6, 1, 5, 8, 7], proof32⟩,
  ⟨5, 3, game38, [6, 1, 4, 8, 7, 2, 9], proof38⟩,
  ⟨6, 3, game56, [2, 4, 9, 8, 1, 7, 5], proof56⟩,
  ⟨7, 3, game55, [8, 1, 2, 4, 9, 6, 5], proof55⟩,
  ⟨8, 3, game43, [2, 4, 9, 6, 1, 5, 7], proof43⟩,
  ⟨9, 3, game55, [2, 4, 8, 1, 7, 6, 5], proof55⟩] (by decide +kernel)

def game300 : Targets := [[0, 1], [2, 3, 4], [3, 5, 6], [1, 4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof300 : Guarded game300 := Binary.certify game300 [
  ⟨0, 1, game4, [2, 4, 3, 5, 6], proof4⟩,
  ⟨1, 0, game21, [2, 3, 4, 5, 6, 7], proof21⟩,
  ⟨2, 1, game2, [5, 6, 3, 4], proof2⟩,
  ⟨3, 1, game3, [2, 4, 5, 6], proof3⟩,
  ⟨4, 1, game2, [5, 6, 3, 2], proof2⟩,
  ⟨5, 1, game2, [2, 4, 3, 6], proof2⟩,
  ⟨6, 1, game2, [2, 4, 3, 5], proof2⟩,
  ⟨7, 1, game4, [2, 4, 3, 5, 6], proof4⟩] (by decide +kernel)

def game301 : Targets := [[0, 1, 2, 3], [3, 6], [4, 5, 6], [2, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof301 : Guarded game301 := Binary.certify game301 [
  ⟨0, 6, game5, [1, 2, 3], proof5⟩,
  ⟨1, 6, game5, [0, 2, 3], proof5⟩,
  ⟨2, 6, game5, [0, 1, 3], proof5⟩,
  ⟨3, 6, game5, [0, 1, 2], proof5⟩,
  ⟨4, 6, game271, [0, 1, 2, 3], proof271⟩,
  ⟨5, 6, game271, [0, 1, 2, 3], proof271⟩,
  ⟨6, 3, game3, [2, 7, 4, 5], proof3⟩,
  ⟨7, 6, game271, [0, 1, 2, 3], proof271⟩] (by decide +kernel)

def game302 : Targets := [[0, 1, 2, 3], [2, 4, 5], [3, 5, 6], [5, 7]]
set_option maxHeartbeats 5000000 in
theorem proof302 : Guarded game302 := Binary.certify game302 [
  ⟨0, 5, game5, [1, 2, 3], proof5⟩,
  ⟨1, 5, game5, [0, 2, 3], proof5⟩,
  ⟨2, 5, game5, [0, 1, 3], proof5⟩,
  ⟨3, 5, game5, [0, 1, 2], proof5⟩,
  ⟨4, 5, game271, [0, 1, 2, 3], proof271⟩,
  ⟨5, 7, game23, [0, 1, 2, 3, 4, 6], proof23⟩,
  ⟨6, 5, game271, [0, 1, 2, 3], proof271⟩,
  ⟨7, 5, game271, [0, 1, 2, 3], proof271⟩] (by decide +kernel)

def game303 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [2, 4, 7], [3, 6, 8], [5, 7, 8], [6, 9], [3, 7, 9]]
set_option maxHeartbeats 5000000 in
theorem proof303 : Guarded game303 := Binary.certify game303 [
  ⟨0, 3, game300, [9, 6, 2, 7, 4, 8, 5, 1], proof300⟩,
  ⟨1, 3, game32, [9, 6, 2, 7, 4, 8, 5], proof32⟩,
  ⟨2, 3, game55, [9, 6, 8, 5, 7, 1, 4], proof55⟩,
  ⟨3, 6, game263, [0, 1, 2, 5, 8, 7, 4, 9], proof263⟩,
  ⟨4, 6, game301, [0, 1, 3, 2, 5, 8, 7, 9], proof301⟩,
  ⟨5, 6, game302, [0, 1, 2, 3, 4, 7, 9, 8], proof302⟩,
  ⟨6, 9, game25, [0, 3, 1, 2, 8, 4, 5, 7], proof25⟩,
  ⟨7, 6, game62, [5, 8, 0, 1, 2, 3, 4, 9], proof62⟩,
  ⟨8, 3, game55, [9, 6, 2, 4, 7, 1, 5], proof55⟩,
  ⟨9, 6, game301, [0, 1, 2, 3, 5, 8, 7, 4], proof301⟩] (by decide +kernel)

def game304 : Targets := [[0, 1, 2, 3], [1, 4, 5], [2, 6, 7], [3, 5, 8], [4, 6, 8], [3, 6, 9], [5, 7, 9]]
set_option maxHeartbeats 5000000 in
theorem proof304 : Guarded game304 := Binary.certify game304 [
  ⟨0, 3, game36, [1, 4, 5, 8, 6, 9, 7, 2], proof36⟩,
  ⟨1, 3, game38, [2, 6, 7, 8, 4, 9, 5], proof38⟩,
  ⟨2, 3, game38, [1, 4, 5, 8, 6, 9, 7], proof38⟩,
  ⟨3, 5, game263, [0, 1, 2, 4, 8, 6, 7, 9], proof263⟩,
  ⟨4, 5, game302, [0, 1, 2, 3, 7, 6, 9, 8], proof302⟩,
  ⟨5, 6, game62, [7, 9, 0, 2, 1, 3, 4, 8], proof62⟩,
  ⟨6, 5, game62, [4, 8, 0, 1, 2, 3, 7, 9], proof62⟩,
  ⟨7, 5, game301, [0, 1, 3, 2, 4, 8, 6, 9], proof301⟩,
  ⟨8, 3, game38, [9, 5, 7, 1, 4, 2, 6], proof38⟩,
  ⟨9, 3, game38, [8, 4, 6, 1, 5, 2, 7], proof38⟩] (by decide +kernel)

def game305 : Targets := [[0, 1, 2], [1, 3, 4], [4, 5, 6], [2, 4, 7], [6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof305 : Guarded game305 := Binary.certify game305 [
  ⟨0, 4, game3, [1, 2, 6, 7], proof3⟩,
  ⟨1, 4, game3, [0, 2, 6, 7], proof3⟩,
  ⟨2, 4, game3, [0, 1, 6, 7], proof3⟩,
  ⟨3, 4, game9, [6, 7, 0, 1, 2], proof9⟩,
  ⟨4, 7, game27, [5, 6, 0, 2, 1, 3], proof27⟩,
  ⟨5, 4, game9, [6, 7, 0, 1, 2], proof9⟩,
  ⟨6, 7, game6, [0, 2, 1, 5, 4, 3], proof6⟩,
  ⟨7, 6, game22, [0, 1, 2, 3, 4], proof22⟩] (by decide +kernel)

def game306 : Targets := [[0, 1, 2], [3, 4], [5, 6, 7], [1, 3, 5, 8], [2, 4, 6, 8], [2, 9], [1, 7, 9]]
set_option maxHeartbeats 5000000 in
theorem proof306 : Guarded game306 := Binary.certify game306 [
  ⟨0, 1, game214, [5, 7, 6, 3, 4, 9, 2, 8], proof214⟩,
  ⟨1, 9, game85, [0, 2, 7, 5, 6, 3, 4, 8], proof85⟩,
  ⟨2, 9, game85, [0, 1, 7, 6, 5, 4, 3, 8], proof85⟩,
  ⟨3, 4, game305, [6, 5, 7, 8, 1, 0, 2, 9], proof305⟩,
  ⟨4, 3, game241, [5, 6, 7, 8, 2, 0, 1, 9], proof241⟩,
  ⟨5, 9, game85, [7, 6, 0, 1, 2, 3, 4, 8], proof85⟩,
  ⟨6, 2, game55, [4, 3, 9, 1, 7, 8, 5], proof55⟩,
  ⟨7, 9, game238, [0, 1, 2, 3, 4, 5, 6, 8], proof238⟩,
  ⟨8, 2, game32, [4, 3, 6, 7, 5, 9, 1], proof32⟩,
  ⟨9, 2, game55, [4, 3, 6, 5, 7, 8, 1], proof55⟩] (by decide +kernel)

def game307 : Targets := [[0, 1, 2], [2, 4], [1, 3, 4], [2, 5, 6], [4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof307 : Guarded game307 := Binary.certify game307 [
  ⟨0, 2, game4, [1, 3, 4, 6, 7], proof4⟩,
  ⟨1, 2, game2, [6, 7, 4, 3], proof2⟩,
  ⟨2, 4, game3, [0, 1, 5, 6], proof3⟩,
  ⟨3, 2, game2, [6, 7, 4, 1], proof2⟩,
  ⟨4, 2, game3, [1, 3, 6, 7], proof3⟩,
  ⟨5, 2, game4, [1, 3, 4, 6, 7], proof4⟩,
  ⟨6, 2, game2, [1, 3, 4, 7], proof2⟩,
  ⟨7, 2, game2, [1, 3, 4, 6], proof2⟩] (by decide +kernel)

def game308 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [1, 7, 8], [2, 5, 9], [6, 8, 9], [3, 6, 10], [5, 7, 10], [9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof308 : Guarded game308 := Binary.certify game308 [
  ⟨0, 1, game307, [2, 5, 9, 7, 10, 8, 6, 3], proof307⟩,
  ⟨1, 9, game197, [0, 2, 3, 8, 7, 4, 6, 5, 10], proof197⟩,
  ⟨2, 5, game108, [0, 1, 3, 7, 8, 10, 9, 6], proof108⟩,
  ⟨3, 6, game108, [0, 1, 2, 8, 7, 9, 10, 5], proof108⟩,
  ⟨4, 1, game307, [2, 5, 9, 7, 10, 8, 6, 3], proof307⟩,
  ⟨5, 9, game202, [0, 2, 1, 3, 8, 7, 4, 6, 10], proof202⟩,
  ⟨6, 9, game200, [0, 2, 1, 3, 4, 5, 8, 7, 10], proof200⟩,
  ⟨7, 9, game203, [0, 2, 1, 3, 4, 5, 6, 8, 10], proof203⟩,
  ⟨8, 9, game204, [0, 2, 1, 3, 4, 6, 5, 10, 7], proof204⟩,
  ⟨9, 10, game198, [0, 3, 1, 2, 4, 5, 6, 7, 8], proof198⟩,
  ⟨10, 9, game198, [0, 2, 1, 3, 4, 6, 5, 8, 7], proof198⟩] (by decide +kernel)

def game309 : Targets := [[0, 1, 2, 3], [2, 5], [3, 6], [1, 4, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof309 : Guarded game309 := Binary.certify game309 [
  ⟨0, 1, game3, [2, 5, 3, 6], proof3⟩,
  ⟨1, 2, game2, [4, 5, 6, 3], proof2⟩,
  ⟨2, 5, game2, [0, 1, 3, 6], proof2⟩,
  ⟨3, 6, game2, [0, 1, 2, 5], proof2⟩,
  ⟨4, 1, game3, [2, 5, 3, 6], proof3⟩,
  ⟨5, 2, game2, [1, 4, 6, 3], proof2⟩,
  ⟨6, 3, game2, [1, 4, 5, 2], proof2⟩] (by decide +kernel)

def game310 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [3, 7], [2, 5, 7], [3, 6, 8], [1, 9], [4, 7, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof310 : Guarded game310 := Binary.certify game310 [
  ⟨0, 1, game162, [4, 9, 7, 8, 2, 5, 6, 3], proof162⟩,
  ⟨1, 9, game241, [4, 6, 5, 8, 3, 0, 2, 7], proof241⟩,
  ⟨2, 3, game309, [6, 4, 1, 5, 8, 9, 7], proof309⟩,
  ⟨3, 7, game161, [4, 5, 1, 6, 0, 2, 8, 9], proof161⟩,
  ⟨4, 1, game57, [2, 5, 7, 6, 8, 3, 9], proof57⟩,
  ⟨5, 3, game55, [2, 7, 6, 4, 1, 8, 9], proof55⟩,
  ⟨6, 3, game43, [2, 7, 5, 8, 9, 4, 1], proof43⟩,
  ⟨7, 3, game55, [2, 5, 8, 4, 9, 6, 1], proof55⟩,
  ⟨8, 3, game43, [2, 5, 7, 6, 1, 4, 9], proof43⟩,
  ⟨9, 1, game57, [2, 5, 7, 6, 8, 3, 4], proof57⟩] (by decide +kernel)

def game311 : Targets := [[0, 1, 2], [1, 3, 4], [2, 5, 6], [3, 7, 8], [1, 6, 7, 9], [8, 9], [2, 4, 8, 10], [5, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof311 : Guarded game311 := Binary.certify game311 [
  ⟨0, 1, game297, [3, 7, 8, 6, 2, 5, 4, 10, 9], proof297⟩,
  ⟨1, 8, game286, [3, 4, 0, 2, 7, 9, 6, 10, 5], proof286⟩,
  ⟨2, 8, game207, [3, 4, 1, 10, 9, 5, 7, 6, 0], proof207⟩,
  ⟨3, 8, game152, [10, 9, 5, 7, 1, 6, 0, 2, 4], proof152⟩,
  ⟨4, 1, game288, [3, 7, 8, 6, 5, 2, 10, 9], proof288⟩,
  ⟨5, 8, game258, [3, 4, 1, 10, 9, 7, 6, 0, 2], proof258⟩,
  ⟨6, 2, game288, [5, 10, 9, 4, 3, 1, 7, 8], proof288⟩,
  ⟨7, 8, game244, [3, 4, 1, 10, 5, 9, 0, 2, 6], proof244⟩,
  ⟨8, 9, game287, [5, 6, 2, 7, 3, 0, 1, 10, 4], proof287⟩,
  ⟨9, 8, game287, [3, 4, 1, 10, 5, 0, 2, 7, 6], proof287⟩,
  ⟨10, 8, game254, [3, 4, 1, 7, 9, 6, 0, 2, 5], proof254⟩] (by decide +kernel)

def game312 : Targets := [[0, 1], [2, 3, 4], [4, 7], [5, 6, 7], [4, 6, 8]]
set_option maxHeartbeats 5000000 in
theorem proof312 : Guarded game312 := Binary.certify game312 [
  ⟨0, 1, game57, [2, 3, 4, 5, 6, 7, 8], proof57⟩,
  ⟨1, 0, game57, [2, 3, 4, 5, 6, 7, 8], proof57⟩,
  ⟨2, 4, game9, [0, 1, 5, 6, 7], proof9⟩,
  ⟨3, 4, game9, [0, 1, 5, 6, 7], proof9⟩,
  ⟨4, 7, game29, [0, 1, 2, 3, 6, 8], proof29⟩,
  ⟨5, 4, game3, [0, 1, 6, 7], proof3⟩,
  ⟨6, 4, game3, [0, 1, 5, 7], proof3⟩,
  ⟨7, 4, game3, [0, 1, 5, 6], proof3⟩,
  ⟨8, 4, game9, [0, 1, 5, 6, 7], proof9⟩] (by decide +kernel)

def game313 : Targets := [[0, 1, 2, 3], [2, 4, 5], [3, 5, 7], [3, 8], [6, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof313 : Guarded game313 := Binary.certify game313 [
  ⟨0, 3, game148, [2, 4, 5, 6, 7, 8], proof148⟩,
  ⟨1, 3, game148, [2, 4, 5, 6, 7, 8], proof148⟩,
  ⟨2, 3, game9, [4, 5, 6, 7, 8], proof9⟩,
  ⟨3, 8, game6, [0, 1, 2, 7, 5, 4], proof6⟩,
  ⟨4, 3, game9, [2, 5, 6, 7, 8], proof9⟩,
  ⟨5, 3, game9, [2, 4, 6, 7, 8], proof9⟩,
  ⟨6, 3, game9, [7, 8, 2, 4, 5], proof9⟩,
  ⟨7, 3, game9, [6, 8, 2, 4, 5], proof9⟩,
  ⟨8, 3, game9, [6, 7, 2, 4, 5], proof9⟩] (by decide +kernel)

def game314 : Targets := [[0, 1, 2], [2, 5], [3, 4, 5, 6], [3, 7, 8], [1, 5, 7, 9], [8, 9], [2, 6, 8, 10], [4, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof314 : Guarded game314 := Binary.certify game314 [
  ⟨0, 2, game191, [6, 5, 4, 3, 1, 9, 7, 10, 8], proof191⟩,
  ⟨1, 2, game246, [6, 4, 3, 5, 10, 9, 7, 8], proof246⟩,
  ⟨2, 5, game312, [0, 1, 3, 7, 8, 4, 10, 9, 6], proof312⟩,
  ⟨3, 8, game149, [10, 9, 4, 0, 1, 2, 7, 5, 6], proof149⟩,
  ⟨4, 8, game260, [3, 6, 5, 10, 9, 0, 1, 2, 7], proof260⟩,
  ⟨5, 2, game241, [6, 4, 3, 10, 9, 1, 7, 8], proof241⟩,
  ⟨6, 2, game176, [1, 9, 5, 7, 10, 4, 3, 8], proof176⟩,
  ⟨7, 8, game313, [3, 6, 4, 5, 10, 9, 0, 1, 2], proof313⟩,
  ⟨8, 9, game79, [0, 1, 2, 7, 3, 4, 6, 5, 10], proof79⟩,
  ⟨9, 8, game61, [3, 6, 4, 5, 10, 0, 1, 2, 7], proof61⟩,
  ⟨10, 8, game234, [3, 6, 5, 4, 0, 1, 2, 7, 9], proof234⟩] (by decide +kernel)

def game315 : Targets := [[0, 1], [2, 3, 4], [3, 5, 6], [4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof315 : Guarded game315 := Binary.certify game315 [
  ⟨0, 1, game21, [2, 3, 4, 5, 6, 7], proof21⟩,
  ⟨1, 0, game21, [2, 3, 4, 5, 6, 7], proof21⟩,
  ⟨2, 3, game9, [0, 1, 4, 6, 7], proof9⟩,
  ⟨3, 4, game3, [0, 1, 5, 6], proof3⟩,
  ⟨4, 3, game3, [0, 1, 6, 7], proof3⟩,
  ⟨5, 3, game9, [0, 1, 4, 6, 7], proof9⟩,
  ⟨6, 3, game3, [0, 1, 4, 7], proof3⟩,
  ⟨7, 3, game3, [0, 1, 4, 6], proof3⟩] (by decide +kernel)

def game316 : Targets := [[0, 1], [2, 3, 4, 5], [5, 7], [4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof316 : Guarded game316 := Binary.certify game316 [
  ⟨0, 1, game24, [2, 3, 4, 5, 6, 7], proof24⟩,
  ⟨1, 0, game24, [2, 3, 4, 5, 6, 7], proof24⟩,
  ⟨2, 4, game3, [0, 1, 5, 7], proof3⟩,
  ⟨3, 4, game3, [0, 1, 5, 7], proof3⟩,
  ⟨4, 5, game3, [0, 1, 6, 7], proof3⟩,
  ⟨5, 7, game9, [0, 1, 2, 3, 4], proof9⟩,
  ⟨6, 4, game3, [0, 1, 5, 7], proof3⟩,
  ⟨7, 5, game3, [0, 1, 4, 6], proof3⟩] (by decide +kernel)

def game317 : Targets := [[0, 1], [2, 3, 4, 5], [1, 2, 6, 7], [3, 6, 8], [7, 8], [4, 7, 9], [5, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof317 : Guarded game317 := Binary.certify game317 [
  ⟨0, 1, game246, [2, 3, 4, 5, 6, 8, 9, 7], proof246⟩,
  ⟨1, 0, game262, [2, 3, 4, 5, 6, 7, 8, 9], proof262⟩,
  ⟨2, 7, game315, [0, 1, 4, 3, 5, 6, 8, 9], proof315⟩,
  ⟨3, 7, game31, [0, 1, 2, 4, 5, 6, 8, 9], proof31⟩,
  ⟨4, 7, game315, [0, 1, 2, 3, 5, 6, 8, 9], proof315⟩,
  ⟨5, 7, game31, [0, 1, 2, 4, 3, 9, 8, 6], proof31⟩,
  ⟨6, 7, game316, [0, 1, 2, 4, 5, 3, 9, 8], proof316⟩,
  ⟨7, 8, game45, [3, 5, 4, 2, 9, 0, 1, 6], proof45⟩,
  ⟨8, 7, game62, [0, 1, 2, 4, 3, 5, 6, 9], proof62⟩,
  ⟨9, 7, game316, [0, 1, 2, 4, 3, 5, 6, 8], proof316⟩] (by decide +kernel)

def game318 : Targets := [[0, 1, 2, 3], [0, 4, 5, 6], [5, 8], [1, 7, 8], [3, 9], [2, 5, 7, 9], [3, 6, 8, 10], [4, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof318 : Guarded game318 := Binary.certify game318 [
  ⟨0, 3, game149, [10, 9, 4, 1, 7, 8, 2, 5, 6], proof149⟩,
  ⟨1, 5, game260, [0, 2, 3, 7, 8, 4, 10, 9, 6], proof260⟩,
  ⟨2, 3, game313, [0, 6, 4, 5, 10, 9, 1, 7, 8], proof313⟩,
  ⟨3, 9, game66, [2, 0, 1, 4, 6, 5, 7, 8, 10], proof66⟩,
  ⟨4, 3, game260, [0, 6, 5, 10, 9, 1, 7, 8, 2], proof260⟩,
  ⟨5, 8, game66, [6, 0, 4, 1, 2, 3, 10, 9, 7], proof66⟩,
  ⟨6, 3, game149, [10, 9, 4, 1, 7, 8, 2, 5, 0], proof149⟩,
  ⟨7, 5, game234, [0, 2, 3, 1, 4, 10, 9, 6, 8], proof234⟩,
  ⟨8, 5, game61, [0, 2, 1, 3, 7, 4, 10, 9, 6], proof61⟩,
  ⟨9, 3, game61, [0, 6, 4, 5, 10, 1, 7, 8, 2], proof61⟩,
  ⟨10, 3, game234, [0, 6, 5, 4, 1, 7, 8, 2, 9], proof234⟩] (by decide +kernel)

def game319 : Targets := [[0, 1, 2, 3], [4, 5], [3, 5, 7], [2, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof319 : Guarded game319 := Binary.certify game319 [
  ⟨0, 2, game2, [3, 7, 5, 4], proof2⟩,
  ⟨1, 2, game2, [3, 7, 5, 4], proof2⟩,
  ⟨2, 3, game3, [4, 5, 6, 7], proof3⟩,
  ⟨3, 5, game4, [0, 1, 2, 6, 7], proof4⟩,
  ⟨4, 5, game18, [0, 1, 3, 2, 6, 7], proof18⟩,
  ⟨5, 4, game24, [0, 1, 2, 3, 6, 7], proof24⟩,
  ⟨6, 2, game2, [3, 7, 5, 4], proof2⟩,
  ⟨7, 3, game3, [2, 6, 4, 5], proof3⟩] (by decide +kernel)

end Cube5.Pattern

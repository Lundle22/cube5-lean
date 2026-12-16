import Cube5.TemplatePart10

namespace Cube5.Pattern

def game352 : Targets := [[0, 1, 2, 3], [4, 5, 6, 7], [1, 4, 8], [3, 7, 9], [2, 5, 8, 9], [3, 4, 10], [2, 6, 10], [9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof352 : Guarded game352 := Binary.certify game352 [
  ⟨0, 2, game219, [5, 6, 4, 7, 1, 8, 9, 10, 3], proof219⟩,
  ⟨1, 3, game80, [7, 4, 6, 5, 8, 10, 9, 2], proof80⟩,
  ⟨2, 9, game154, [5, 7, 4, 6, 0, 1, 3, 8, 10], proof154⟩,
  ⟨3, 9, game172, [5, 7, 4, 6, 0, 1, 2, 8, 10], proof172⟩,
  ⟨4, 3, game85, [1, 8, 7, 6, 5, 10, 9, 2], proof85⟩,
  ⟨5, 2, game75, [1, 8, 4, 6, 7, 9, 10, 3], proof75⟩,
  ⟨6, 2, game75, [1, 8, 4, 5, 7, 9, 10, 3], proof75⟩,
  ⟨7, 3, game78, [1, 4, 8, 10, 9, 6, 5, 2], proof78⟩,
  ⟨8, 3, game129, [1, 4, 7, 5, 6, 9, 10, 2], proof129⟩,
  ⟨9, 10, game351, [0, 3, 1, 2, 6, 7, 4, 5, 8], proof351⟩,
  ⟨10, 9, game144, [5, 7, 4, 6, 0, 1, 2, 3, 8], proof144⟩] (by decide +kernel)

def game353 : Targets := [[0, 1, 2], [3, 4], [5, 6, 7], [1, 5, 8], [2, 4, 7, 8], [2, 6, 9], [3, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof353 : Guarded game353 := Binary.certify game353 [
  ⟨0, 2, game7, [6, 7, 5, 4, 3, 1, 8, 9], proof7⟩,
  ⟨1, 8, game31, [3, 4, 5, 7, 6, 0, 2, 9], proof31⟩,
  ⟨2, 8, game30, [0, 1, 3, 4, 5, 7, 6, 9], proof30⟩,
  ⟨3, 4, game237, [0, 1, 2, 7, 5, 6, 8, 9], proof237⟩,
  ⟨4, 3, game138, [0, 2, 1, 9, 6, 5, 8, 7], proof138⟩,
  ⟨5, 8, game31, [3, 4, 0, 1, 2, 7, 6, 9], proof31⟩,
  ⟨6, 8, game30, [3, 4, 5, 7, 0, 1, 2, 9], proof30⟩,
  ⟨7, 8, game31, [3, 4, 0, 1, 2, 5, 6, 9], proof31⟩,
  ⟨8, 3, game178, [0, 2, 1, 4, 7, 9, 6, 5], proof178⟩,
  ⟨9, 8, game53, [3, 4, 0, 1, 2, 5, 7, 6], proof53⟩] (by decide +kernel)

def game354 : Targets := [[0, 1, 2], [0, 3, 4], [1, 5, 6], [3, 5, 7], [2, 4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof354 : Guarded game354 := Binary.certify game354 [
  ⟨0, 1, game24, [2, 6, 7, 4, 5, 3], proof24⟩,
  ⟨1, 0, game24, [2, 4, 7, 6, 3, 5], proof24⟩,
  ⟨2, 0, game21, [1, 5, 6, 3, 7, 4], proof21⟩,
  ⟨3, 0, game24, [2, 4, 6, 7, 1, 5], proof24⟩,
  ⟨4, 0, game21, [1, 5, 6, 3, 7, 2], proof21⟩,
  ⟨5, 0, game23, [2, 4, 6, 7, 1, 3], proof23⟩,
  ⟨6, 0, game6, [2, 4, 7, 1, 5, 3], proof6⟩,
  ⟨7, 0, game6, [2, 4, 6, 3, 5, 1], proof6⟩] (by decide +kernel)

def game355 : Targets := [[0, 1, 2, 3, 4], [2, 5], [4, 7], [3, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof355 : Guarded game355 := Binary.certify game355 [
  ⟨0, 2, game2, [3, 6, 7, 4], proof2⟩,
  ⟨1, 2, game2, [3, 6, 7, 4], proof2⟩,
  ⟨2, 5, game24, [0, 1, 3, 4, 6, 7], proof24⟩,
  ⟨3, 4, game3, [2, 5, 6, 7], proof3⟩,
  ⟨4, 7, game14, [0, 1, 3, 2, 5], proof14⟩,
  ⟨5, 2, game2, [3, 6, 7, 4], proof2⟩,
  ⟨6, 3, game3, [2, 5, 4, 7], proof3⟩,
  ⟨7, 4, game3, [2, 5, 3, 6], proof3⟩] (by decide +kernel)

def game356 : Targets := [[0, 1, 2, 3, 4], [2, 5], [3, 6], [4, 7]]
set_option maxHeartbeats 5000000 in
theorem proof356 : Guarded game356 := Binary.certify game356 [
  ⟨0, 2, game3, [3, 6, 4, 7], proof3⟩,
  ⟨1, 2, game3, [3, 6, 4, 7], proof3⟩,
  ⟨2, 5, game23, [0, 1, 3, 4, 6, 7], proof23⟩,
  ⟨3, 6, game23, [0, 1, 2, 4, 5, 7], proof23⟩,
  ⟨4, 7, game23, [0, 1, 2, 3, 5, 6], proof23⟩,
  ⟨5, 2, game3, [3, 6, 4, 7], proof3⟩,
  ⟨6, 3, game3, [2, 5, 4, 7], proof3⟩,
  ⟨7, 4, game3, [2, 5, 3, 6], proof3⟩] (by decide +kernel)

def game357 : Targets := [[0, 1], [0, 2, 3, 4, 5], [2, 6, 7], [3, 6, 8], [1, 7, 8], [4, 7, 9], [5, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof357 : Guarded game357 := Binary.certify game357 [
  ⟨0, 1, game354, [6, 7, 2, 8, 3, 9, 4, 5], proof354⟩,
  ⟨1, 0, game307, [2, 6, 7, 3, 8, 4, 9, 5], proof307⟩,
  ⟨2, 7, game300, [1, 0, 6, 8, 3, 9, 5, 4], proof300⟩,
  ⟨3, 7, game45, [2, 4, 0, 5, 1, 6, 8, 9], proof45⟩,
  ⟨4, 7, game300, [1, 0, 6, 8, 3, 9, 5, 2], proof300⟩,
  ⟨5, 7, game45, [2, 4, 0, 3, 1, 9, 8, 6], proof45⟩,
  ⟨6, 7, game355, [2, 4, 0, 5, 3, 1, 9, 8], proof355⟩,
  ⟨7, 8, game356, [3, 5, 0, 2, 4, 1, 6, 9], proof356⟩,
  ⟨8, 7, game356, [2, 4, 0, 3, 5, 1, 6, 9], proof356⟩,
  ⟨9, 7, game355, [2, 4, 0, 3, 5, 1, 6, 8], proof355⟩] (by decide +kernel)

def game358 : Targets := [[0, 1, 2, 3], [1, 4, 5], [3, 5, 6], [2, 6, 7], [4, 6, 8], [5, 7, 9], [3, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof358 : Guarded game358 := Binary.certify game358 [
  ⟨0, 3, game36, [1, 4, 5, 8, 6, 9, 7, 2], proof36⟩,
  ⟨1, 3, game38, [2, 6, 7, 8, 4, 9, 5], proof38⟩,
  ⟨2, 3, game38, [1, 4, 5, 8, 6, 9, 7], proof38⟩,
  ⟨3, 5, game7, [0, 1, 2, 9, 8, 7, 6, 4], proof7⟩,
  ⟨4, 5, game46, [0, 1, 2, 3, 7, 6, 9, 8], proof46⟩,
  ⟨5, 6, game45, [0, 2, 1, 3, 4, 7, 9, 8], proof45⟩,
  ⟨6, 5, game45, [0, 1, 2, 3, 7, 4, 8, 9], proof45⟩,
  ⟨7, 5, game40, [0, 1, 3, 2, 9, 8, 4, 6], proof40⟩,
  ⟨8, 3, game38, [9, 5, 7, 1, 4, 2, 6], proof38⟩,
  ⟨9, 3, game38, [8, 4, 6, 1, 5, 2, 7], proof38⟩] (by decide +kernel)

def game359 : Targets := [[0, 1, 2], [1, 3, 4, 5], [2, 4, 7], [5, 8], [3, 6, 7, 8], [1, 6, 9], [2, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof359 : Guarded game359 := Binary.certify game359 [
  ⟨0, 1, game157, [3, 6, 7, 8, 4, 2, 9, 5], proof157⟩,
  ⟨1, 2, game55, [9, 6, 4, 3, 5, 7, 8], proof55⟩,
  ⟨2, 8, game161, [3, 5, 1, 4, 6, 9, 7, 0], proof161⟩,
  ⟨3, 2, game38, [9, 1, 6, 4, 5, 7, 8], proof38⟩,
  ⟨4, 2, game43, [9, 6, 1, 7, 8, 3, 5], proof43⟩,
  ⟨5, 8, game158, [6, 9, 1, 7, 2, 4, 0, 3], proof158⟩,
  ⟨6, 2, game55, [9, 1, 7, 3, 8, 4, 5], proof55⟩,
  ⟨7, 2, game43, [9, 1, 6, 4, 5, 3, 8], proof43⟩,
  ⟨8, 5, game241, [3, 7, 6, 4, 2, 0, 1, 9], proof241⟩,
  ⟨9, 2, game309, [4, 3, 1, 5, 7, 6, 8], proof309⟩] (by decide +kernel)

def game360 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [1, 7, 8], [2, 4, 9], [3, 8, 9], [3, 5, 10], [2, 7, 10], [6, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof360 : Guarded game360 := Binary.certify game360 [
  ⟨0, 1, game97, [4, 2, 9, 7, 10, 8, 3, 5, 6], proof97⟩,
  ⟨1, 2, game84, [7, 8, 4, 5, 6, 3, 9, 10], proof84⟩,
  ⟨2, 9, game202, [4, 6, 1, 5, 8, 7, 0, 3, 10], proof202⟩,
  ⟨3, 9, game200, [4, 6, 1, 5, 0, 2, 8, 7, 10], proof200⟩,
  ⟨4, 2, game76, [7, 1, 8, 5, 6, 3, 9, 10], proof76⟩,
  ⟨5, 2, game108, [4, 1, 6, 7, 8, 10, 3, 9], proof108⟩,
  ⟨6, 1, game307, [4, 2, 9, 7, 10, 8, 3, 5], proof307⟩,
  ⟨7, 2, game25, [4, 1, 5, 6, 8, 10, 3, 9], proof25⟩,
  ⟨8, 2, game129, [7, 1, 4, 5, 6, 3, 9, 10], proof129⟩,
  ⟨9, 10, game198, [5, 6, 1, 4, 0, 2, 3, 7, 8], proof198⟩,
  ⟨10, 9, game198, [4, 6, 1, 5, 0, 3, 2, 8, 7], proof198⟩] (by decide +kernel)

def game361 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [2, 7], [5, 8], [3, 6, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof361 : Guarded game361 := Binary.certify game361 [
  ⟨0, 1, game23, [3, 6, 7, 8, 2, 5], proof23⟩,
  ⟨1, 2, game24, [3, 7, 6, 8, 4, 5], proof24⟩,
  ⟨2, 7, game16, [0, 3, 1, 4, 6, 5, 8], proof16⟩,
  ⟨3, 2, game24, [1, 4, 6, 5, 7, 8], proof24⟩,
  ⟨4, 1, game23, [3, 6, 7, 8, 2, 5], proof23⟩,
  ⟨5, 8, game16, [4, 6, 1, 0, 3, 2, 7], proof16⟩,
  ⟨6, 2, game50, [1, 4, 5, 3, 7, 8], proof50⟩,
  ⟨7, 2, game24, [1, 4, 6, 5, 3, 8], proof24⟩,
  ⟨8, 5, game24, [0, 1, 3, 2, 6, 7], proof24⟩] (by decide +kernel)

def game362 : Targets := [[0, 1, 2, 3], [0, 4, 5, 6], [1, 4, 7, 8], [2, 7, 9], [6, 8, 9], [5, 7, 10], [3, 8, 10], [0, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof362 : Guarded game362 := Binary.certify game362 [
  ⟨0, 7, game88, [1, 2, 3, 4, 5, 6, 10, 9, 8], proof88⟩,
  ⟨1, 0, game97, [2, 9, 7, 6, 8, 5, 10, 3, 4], proof97⟩,
  ⟨2, 0, game107, [1, 4, 8, 7, 3, 10, 6, 9, 5], proof107⟩,
  ⟨3, 0, game107, [1, 4, 7, 8, 2, 9, 5, 10, 6], proof107⟩,
  ⟨4, 0, game97, [2, 9, 7, 6, 8, 5, 10, 3, 1], proof97⟩,
  ⟨5, 0, game107, [1, 4, 8, 7, 6, 9, 3, 10, 2], proof107⟩,
  ⟨6, 0, game107, [1, 4, 7, 8, 5, 10, 2, 9, 3], proof107⟩,
  ⟨7, 9, game293, [6, 0, 5, 4, 2, 1, 3, 10, 8], proof293⟩,
  ⟨8, 9, game293, [2, 0, 3, 1, 6, 4, 5, 10, 7], proof293⟩,
  ⟨9, 10, game361, [3, 0, 2, 1, 5, 6, 4, 7, 8], proof361⟩,
  ⟨10, 9, game361, [2, 0, 3, 1, 6, 5, 4, 8, 7], proof361⟩] (by decide +kernel)

def game363 : Targets := [[0, 1, 2], [1, 3, 4], [5, 6, 7], [6, 8], [2, 4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof363 : Guarded game363 := Binary.certify game363 [
  ⟨0, 1, game24, [2, 4, 7, 8, 5, 6], proof24⟩,
  ⟨1, 2, game27, [3, 4, 5, 7, 6, 8], proof27⟩,
  ⟨2, 1, game22, [4, 7, 8, 5, 6], proof22⟩,
  ⟨3, 1, game24, [2, 4, 7, 8, 5, 6], proof24⟩,
  ⟨4, 1, game22, [2, 7, 8, 5, 6], proof22⟩,
  ⟨5, 6, game42, [7, 8, 2, 4, 0, 1, 3], proof42⟩,
  ⟨6, 8, game11, [5, 7, 0, 2, 1, 3, 4], proof11⟩,
  ⟨7, 6, game21, [0, 1, 2, 3, 4, 8], proof21⟩,
  ⟨8, 6, game21, [0, 1, 2, 3, 4, 7], proof21⟩] (by decide +kernel)

def game364 : Targets := [[0, 1, 2, 3], [1, 4, 5], [6, 7, 8], [2, 4, 6, 9], [3, 8, 9], [3, 10], [2, 7, 10], [5, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof364 : Guarded game364 := Binary.certify game364 [
  ⟨0, 2, game88, [1, 4, 5, 6, 7, 8, 10, 3, 9], proof88⟩,
  ⟨1, 3, game78, [8, 7, 6, 5, 4, 10, 2, 9], proof78⟩,
  ⟨2, 3, game89, [8, 7, 6, 1, 4, 5, 10, 9], proof89⟩,
  ⟨3, 10, game363, [0, 1, 2, 5, 4, 7, 8, 6, 9], proof363⟩,
  ⟨4, 3, game84, [1, 5, 8, 6, 7, 9, 10, 2], proof84⟩,
  ⟨5, 3, game85, [1, 4, 8, 7, 6, 10, 9, 2], proof85⟩,
  ⟨6, 3, game84, [8, 7, 1, 4, 5, 2, 10, 9], proof84⟩,
  ⟨7, 3, game85, [8, 6, 1, 5, 4, 10, 2, 9], proof85⟩,
  ⟨8, 3, game78, [1, 5, 4, 7, 6, 10, 9, 2], proof78⟩,
  ⟨9, 3, game89, [1, 5, 4, 8, 6, 7, 10, 2], proof89⟩,
  ⟨10, 3, game77, [1, 5, 4, 8, 7, 6, 9, 2], proof77⟩] (by decide +kernel)

def game365 : Targets := [[0, 1, 2], [3, 4, 5], [0, 3, 6, 7], [1, 4, 6, 8], [7, 8], [2, 7, 9], [5, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof365 : Guarded game365 := Binary.certify game365 [
  ⟨0, 7, game300, [2, 1, 3, 5, 4, 9, 8, 6], proof300⟩,
  ⟨1, 7, game315, [0, 2, 3, 4, 5, 6, 8, 9], proof315⟩,
  ⟨2, 7, game300, [0, 1, 3, 5, 4, 9, 8, 6], proof300⟩,
  ⟨3, 7, game213, [0, 2, 1, 9, 8, 5, 6, 4], proof213⟩,
  ⟨4, 7, game7, [0, 2, 1, 3, 5, 6, 8, 9], proof7⟩,
  ⟨5, 7, game214, [0, 2, 1, 3, 4, 9, 8, 6], proof214⟩,
  ⟨6, 7, game215, [0, 2, 1, 3, 5, 4, 9, 8], proof215⟩,
  ⟨7, 8, game7, [4, 5, 3, 9, 2, 6, 0, 1], proof7⟩,
  ⟨8, 7, game7, [0, 2, 1, 9, 5, 6, 4, 3], proof7⟩,
  ⟨9, 7, game213, [0, 2, 1, 3, 4, 5, 6, 8], proof213⟩] (by decide +kernel)

def game366 : Targets := [[0, 1, 2], [2, 5], [3, 4, 5], [5, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof366 : Guarded game366 := Binary.certify game366 [
  ⟨0, 5, game1, [1, 2], proof1⟩,
  ⟨1, 5, game1, [0, 2], proof1⟩,
  ⟨2, 5, game1, [0, 1], proof1⟩,
  ⟨3, 5, game5, [0, 1, 2], proof5⟩,
  ⟨4, 5, game5, [0, 1, 2], proof5⟩,
  ⟨5, 2, game3, [3, 4, 6, 7], proof3⟩,
  ⟨6, 5, game5, [0, 1, 2], proof5⟩,
  ⟨7, 5, game5, [0, 1, 2], proof5⟩] (by decide +kernel)

def game367 : Targets := [[0, 1, 2], [3, 4, 5], [1, 4, 6, 7], [2, 6, 8], [5, 7, 8], [2, 5, 9], [7, 9]]
set_option maxHeartbeats 5000000 in
theorem proof367 : Guarded game367 := Binary.certify game367 [
  ⟨0, 2, game157, [1, 6, 4, 7, 3, 5, 8, 9], proof157⟩,
  ⟨1, 7, game263, [3, 4, 5, 6, 8, 2, 9, 0], proof263⟩,
  ⟨2, 7, game30, [0, 1, 6, 8, 3, 4, 5, 9], proof30⟩,
  ⟨3, 5, game300, [9, 7, 0, 2, 1, 8, 6, 4], proof300⟩,
  ⟨4, 5, game32, [9, 7, 0, 2, 1, 8, 6], proof32⟩,
  ⟨5, 7, game251, [3, 4, 0, 1, 2, 6, 8, 9], proof251⟩,
  ⟨6, 7, game263, [3, 4, 5, 0, 1, 2, 9, 8], proof263⟩,
  ⟨7, 9, game89, [3, 5, 4, 0, 1, 2, 8, 6], proof89⟩,
  ⟨8, 5, game55, [9, 7, 0, 1, 2, 4, 6], proof55⟩,
  ⟨9, 7, game366, [3, 4, 5, 0, 1, 2, 6, 8], proof366⟩] (by decide +kernel)

def game368 : Targets := [[0, 1, 2, 3], [4, 5, 6], [2, 5, 7], [3, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof368 : Guarded game368 := Binary.certify game368 [
  ⟨0, 2, game4, [3, 7, 6, 4, 5], proof4⟩,
  ⟨1, 2, game4, [3, 7, 6, 4, 5], proof4⟩,
  ⟨2, 3, game2, [4, 6, 5, 7], proof2⟩,
  ⟨3, 2, game2, [4, 5, 6, 7], proof2⟩,
  ⟨4, 2, game2, [3, 7, 6, 5], proof2⟩,
  ⟨5, 2, game2, [3, 7, 6, 4], proof2⟩,
  ⟨6, 2, game3, [3, 7, 4, 5], proof3⟩,
  ⟨7, 2, game2, [4, 5, 6, 3], proof2⟩] (by decide +kernel)

def game369 : Targets := [[0, 1, 2], [3, 4, 5, 6], [5, 7], [2, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof369 : Guarded game369 := Binary.certify game369 [
  ⟨0, 2, game14, [3, 4, 6, 5, 7], proof14⟩,
  ⟨1, 2, game14, [3, 4, 6, 5, 7], proof14⟩,
  ⟨2, 5, game3, [0, 1, 6, 7], proof3⟩,
  ⟨3, 2, game2, [4, 6, 5, 7], proof2⟩,
  ⟨4, 2, game2, [3, 6, 5, 7], proof2⟩,
  ⟨5, 7, game148, [0, 1, 2, 3, 4, 6], proof148⟩,
  ⟨6, 2, game2, [3, 4, 5, 7], proof2⟩,
  ⟨7, 5, game2, [0, 1, 2, 6], proof2⟩] (by decide +kernel)

def game370 : Targets := [[0, 1, 2, 3], [4, 5, 6, 7], [0, 4, 8], [1, 5, 8], [2, 6, 9], [3, 7, 9], [8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof370 : Guarded game370 := Binary.certify game370 [
  ⟨0, 8, game368, [4, 5, 6, 7, 1, 2, 3, 9], proof368⟩,
  ⟨1, 8, game368, [4, 5, 6, 7, 0, 2, 3, 9], proof368⟩,
  ⟨2, 8, game369, [0, 1, 3, 4, 5, 6, 7, 9], proof369⟩,
  ⟨3, 8, game369, [0, 1, 2, 4, 5, 7, 6, 9], proof369⟩,
  ⟨4, 8, game368, [0, 1, 2, 3, 5, 6, 7, 9], proof368⟩,
  ⟨5, 8, game368, [0, 1, 2, 3, 4, 6, 7, 9], proof368⟩,
  ⟨6, 8, game369, [4, 5, 7, 0, 1, 2, 3, 9], proof369⟩,
  ⟨7, 8, game369, [4, 5, 6, 0, 1, 3, 2, 9], proof369⟩,
  ⟨8, 9, game141, [2, 3, 0, 1, 6, 7, 4, 5], proof141⟩,
  ⟨9, 8, game141, [0, 1, 2, 3, 4, 5, 6, 7], proof141⟩] (by decide +kernel)

def game371 : Targets := [[0, 1, 2], [3, 4, 5], [1, 3, 6, 7], [2, 6, 8], [7, 8], [4, 7, 9], [5, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof371 : Guarded game371 := Binary.certify game371 [
  ⟨0, 7, game7, [3, 4, 5, 1, 2, 9, 8, 6], proof7⟩,
  ⟨1, 7, game7, [3, 4, 5, 0, 2, 9, 8, 6], proof7⟩,
  ⟨2, 7, game31, [0, 1, 3, 4, 5, 6, 8, 9], proof31⟩,
  ⟨3, 7, game7, [0, 1, 2, 4, 5, 6, 8, 9], proof7⟩,
  ⟨4, 7, game7, [0, 1, 2, 3, 5, 6, 8, 9], proof7⟩,
  ⟨5, 7, game31, [3, 4, 0, 1, 2, 9, 8, 6], proof31⟩,
  ⟨6, 7, game34, [3, 4, 5, 0, 1, 2, 9, 8], proof34⟩,
  ⟨7, 8, game7, [0, 2, 1, 9, 4, 6, 3, 5], proof7⟩,
  ⟨8, 7, game28, [0, 1, 2, 3, 4, 5, 6, 9], proof28⟩,
  ⟨9, 7, game34, [0, 1, 2, 3, 4, 5, 6, 8], proof34⟩] (by decide +kernel)

def game372 : Targets := [[0, 1, 2], [3, 4], [5, 6, 7], [2, 4, 8], [1, 6, 8], [2, 7, 9], [3, 5, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof372 : Guarded game372 := Binary.certify game372 [
  ⟨0, 2, game300, [4, 3, 1, 6, 8, 7, 5, 9], proof300⟩,
  ⟨1, 2, game55, [4, 3, 7, 5, 6, 9, 8], proof55⟩,
  ⟨2, 8, game30, [0, 1, 3, 4, 5, 6, 7, 9], proof30⟩,
  ⟨3, 4, game76, [0, 1, 2, 6, 8, 7, 9, 5], proof76⟩,
  ⟨4, 3, game241, [5, 7, 6, 9, 2, 0, 1, 8], proof241⟩,
  ⟨5, 8, game31, [3, 4, 0, 1, 2, 6, 7, 9], proof31⟩,
  ⟨6, 8, game31, [3, 4, 0, 1, 2, 5, 7, 9], proof31⟩,
  ⟨7, 2, game55, [4, 3, 1, 8, 6, 9, 5], proof55⟩,
  ⟨8, 4, game89, [0, 1, 2, 3, 9, 5, 6, 7], proof89⟩,
  ⟨9, 2, game32, [4, 3, 1, 6, 8, 7, 5], proof32⟩] (by decide +kernel)

def game373 : Targets := [[0, 1, 2], [1, 3, 4, 5], [2, 3, 6, 7], [5, 8], [4, 6, 8], [5, 7, 9], [2, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof373 : Guarded game373 := Binary.certify game373 [
  ⟨0, 2, game162, [1, 3, 5, 4, 7, 9, 6, 8], proof162⟩,
  ⟨1, 2, game57, [7, 9, 5, 6, 4, 8, 3], proof57⟩,
  ⟨2, 5, game31, [0, 1, 3, 7, 6, 9, 8, 4], proof31⟩,
  ⟨3, 2, game57, [7, 9, 5, 6, 4, 8, 1], proof57⟩,
  ⟨4, 5, game160, [3, 7, 2, 6, 0, 1, 9, 8], proof160⟩,
  ⟨5, 8, game300, [9, 7, 0, 1, 2, 4, 3, 6], proof300⟩,
  ⟨6, 5, game159, [0, 1, 2, 3, 7, 4, 8, 9], proof159⟩,
  ⟨7, 5, game158, [0, 1, 2, 4, 6, 8, 3, 9], proof158⟩,
  ⟨8, 5, game161, [3, 7, 2, 6, 0, 1, 4, 9], proof161⟩,
  ⟨9, 5, game162, [3, 7, 2, 6, 0, 1, 4, 8], proof162⟩] (by decide +kernel)

def game374 : Targets := [[0, 1, 2], [3, 4, 5], [2, 5, 7], [6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof374 : Guarded game374 := Binary.certify game374 [
  ⟨0, 2, game9, [6, 7, 3, 4, 5], proof9⟩,
  ⟨1, 2, game9, [6, 7, 3, 4, 5], proof9⟩,
  ⟨2, 5, game3, [0, 1, 6, 7], proof3⟩,
  ⟨3, 2, game3, [4, 5, 6, 7], proof3⟩,
  ⟨4, 2, game3, [3, 5, 6, 7], proof3⟩,
  ⟨5, 2, game3, [3, 4, 6, 7], proof3⟩,
  ⟨6, 7, game148, [0, 1, 2, 3, 4, 5], proof148⟩,
  ⟨7, 6, game50, [0, 1, 2, 3, 4, 5], proof50⟩] (by decide +kernel)

def game375 : Targets := [[0, 1, 2], [3, 4, 5, 6], [1, 4, 7], [0, 3, 7, 8], [2, 5, 9], [7, 9], [6, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof375 : Guarded game375 := Binary.certify game375 [
  ⟨0, 7, game319, [3, 4, 6, 5, 1, 2, 8, 9], proof319⟩,
  ⟨1, 7, game319, [3, 4, 6, 5, 0, 2, 8, 9], proof319⟩,
  ⟨2, 7, game316, [0, 1, 3, 4, 6, 5, 8, 9], proof316⟩,
  ⟨3, 7, game215, [0, 1, 2, 4, 6, 5, 8, 9], proof215⟩,
  ⟨4, 7, game215, [0, 1, 2, 3, 6, 5, 8, 9], proof215⟩,
  ⟨5, 7, game34, [3, 4, 6, 0, 1, 2, 8, 9], proof34⟩,
  ⟨6, 7, game374, [0, 1, 2, 3, 4, 5, 8, 9], proof374⟩,
  ⟨7, 9, game40, [5, 6, 3, 4, 8, 0, 2, 1], proof40⟩,
  ⟨8, 7, game369, [0, 1, 2, 3, 4, 6, 5, 9], proof369⟩,
  ⟨9, 7, game67, [0, 1, 2, 3, 4, 6, 5, 8], proof67⟩] (by decide +kernel)

def game376 : Targets := [[0, 1, 2], [1, 3, 4], [5, 6, 7], [2, 6, 8], [2, 9], [4, 7, 9], [3, 5, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof376 : Guarded game376 := Binary.certify game376 [
  ⟨0, 2, game250, [1, 3, 4, 6, 5, 7, 8, 9], proof250⟩,
  ⟨1, 2, game43, [6, 5, 7, 8, 3, 9, 4], proof43⟩,
  ⟨2, 9, game28, [3, 4, 1, 5, 7, 6, 0, 8], proof28⟩,
  ⟨3, 2, game32, [1, 4, 6, 5, 7, 8, 9], proof32⟩,
  ⟨4, 2, game55, [1, 3, 6, 5, 7, 8, 9], proof55⟩,
  ⟨5, 2, game32, [6, 7, 1, 3, 4, 8, 9], proof32⟩,
  ⟨6, 2, game43, [1, 3, 4, 8, 5, 9, 7], proof43⟩,
  ⟨7, 2, game55, [6, 5, 1, 3, 4, 8, 9], proof55⟩,
  ⟨8, 2, game56, [1, 3, 4, 6, 5, 7, 9], proof56⟩,
  ⟨9, 2, game38, [8, 3, 5, 1, 4, 6, 7], proof38⟩] (by decide +kernel)

def game377 : Targets := [[0, 1, 2], [3, 4, 5], [1, 6, 7], [3, 6, 8], [5, 7, 8], [4, 7, 9], [2, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof377 : Guarded game377 := Binary.certify game377 [
  ⟨0, 7, game7, [4, 5, 3, 1, 2, 6, 8, 9], proof7⟩,
  ⟨1, 7, game7, [4, 5, 3, 0, 2, 6, 8, 9], proof7⟩,
  ⟨2, 7, game31, [0, 1, 4, 5, 3, 9, 8, 6], proof31⟩,
  ⟨3, 7, game31, [4, 5, 0, 1, 2, 6, 8, 9], proof31⟩,
  ⟨4, 7, game7, [0, 1, 2, 5, 3, 9, 8, 6], proof7⟩,
  ⟨5, 7, game7, [0, 1, 2, 4, 3, 9, 8, 6], proof7⟩,
  ⟨6, 7, game34, [0, 1, 2, 4, 5, 3, 9, 8], proof34⟩,
  ⟨7, 8, game28, [0, 2, 1, 3, 5, 4, 6, 9], proof28⟩,
  ⟨8, 7, game28, [0, 1, 2, 4, 5, 3, 9, 6], proof28⟩,
  ⟨9, 7, game34, [4, 5, 3, 0, 1, 2, 6, 8], proof34⟩] (by decide +kernel)

def game378 : Targets := [[0, 1, 2], [3, 4, 5], [0, 3, 6, 7], [2, 5, 6, 8], [7, 8], [6, 9], [1, 4, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof378 : Guarded game378 := Binary.certify game378 [
  ⟨0, 6, game214, [3, 5, 4, 2, 1, 7, 8, 9], proof214⟩,
  ⟨1, 6, game31, [0, 2, 3, 5, 4, 7, 8, 9], proof31⟩,
  ⟨2, 6, game214, [3, 5, 4, 0, 1, 7, 8, 9], proof214⟩,
  ⟨3, 6, game214, [0, 2, 1, 5, 4, 7, 8, 9], proof214⟩,
  ⟨4, 6, game31, [3, 5, 0, 2, 1, 7, 8, 9], proof31⟩,
  ⟨5, 6, game214, [0, 2, 1, 3, 4, 7, 8, 9], proof214⟩,
  ⟨6, 9, game237, [1, 0, 2, 4, 3, 5, 7, 8], proof237⟩,
  ⟨7, 8, game374, [1, 2, 0, 4, 5, 3, 9, 6], proof374⟩,
  ⟨8, 7, game237, [0, 1, 2, 3, 4, 5, 9, 6], proof237⟩,
  ⟨9, 6, game374, [0, 2, 1, 3, 5, 4, 7, 8], proof374⟩] (by decide +kernel)

def game379 : Targets := [[0, 1, 2, 3], [0, 4, 5, 6], [1, 4, 7], [2, 5, 8], [3, 7, 8], [3, 6, 9], [5, 7, 9]]
set_option maxHeartbeats 5000000 in
theorem proof379 : Guarded game379 := Binary.certify game379 [
  ⟨0, 3, game158, [2, 8, 5, 1, 4, 7, 6, 9], proof158⟩,
  ⟨1, 3, game160, [0, 6, 5, 4, 2, 8, 9, 7], proof160⟩,
  ⟨2, 3, game157, [0, 6, 4, 5, 1, 7, 9, 8], proof157⟩,
  ⟨3, 5, game31, [6, 9, 0, 2, 1, 8, 7, 4], proof31⟩,
  ⟨4, 3, game159, [0, 6, 5, 2, 8, 1, 7, 9], proof159⟩,
  ⟨5, 3, game31, [2, 8, 0, 6, 4, 9, 7, 1], proof31⟩,
  ⟨6, 3, game158, [2, 8, 5, 1, 4, 7, 0, 9], proof158⟩,
  ⟨7, 3, game161, [0, 6, 5, 4, 2, 8, 1, 9], proof161⟩,
  ⟨8, 3, game157, [0, 6, 4, 5, 1, 7, 9, 2], proof157⟩,
  ⟨9, 3, game162, [0, 6, 5, 4, 2, 8, 1, 7], proof162⟩] (by decide +kernel)

def game380 : Targets := [[0, 1, 2, 3], [0, 4, 5], [1, 6, 7], [2, 5, 6, 8], [3, 7, 9], [4, 8, 9], [5, 7, 10], [2, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof380 : Guarded game380 := Binary.certify game380 [
  ⟨0, 2, game103, [1, 6, 7, 8, 9, 4, 3, 10, 5], proof103⟩,
  ⟨1, 5, game245, [4, 8, 9, 6, 7, 0, 2, 3, 10], proof245⟩,
  ⟨2, 5, game209, [4, 8, 9, 0, 1, 3, 6, 7, 10], proof209⟩,
  ⟨3, 2, game98, [1, 6, 7, 0, 4, 5, 8, 9, 10], proof98⟩,
  ⟨4, 5, game224, [6, 1, 7, 0, 2, 3, 10, 9, 8], proof224⟩,
  ⟨5, 7, game200, [1, 3, 2, 0, 6, 8, 10, 9, 4], proof200⟩,
  ⟨6, 5, game99, [4, 8, 9, 0, 2, 1, 3, 10, 7], proof99⟩,
  ⟨7, 5, game79, [4, 8, 9, 6, 1, 0, 2, 3, 10], proof79⟩,
  ⟨8, 2, game103, [1, 6, 7, 0, 5, 4, 10, 3, 9], proof103⟩,
  ⟨9, 5, game243, [4, 8, 10, 2, 6, 1, 7, 0, 3], proof243⟩,
  ⟨10, 2, game98, [1, 6, 7, 8, 4, 9, 0, 5, 3], proof98⟩] (by decide +kernel)

def game381 : Targets := [[0, 1, 2, 3], [1, 4, 5], [3, 5, 7], [2, 6, 7], [4, 6, 8], [5, 6, 9], [3, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof381 : Guarded game381 := Binary.certify game381 [
  ⟨0, 3, game158, [2, 7, 6, 1, 4, 5, 8, 9], proof158⟩,
  ⟨1, 3, game174, [2, 7, 6, 8, 4, 9, 5], proof174⟩,
  ⟨2, 5, game7, [0, 1, 3, 7, 6, 9, 8, 4], proof7⟩,
  ⟨3, 5, game7, [0, 1, 2, 9, 8, 7, 6, 4], proof7⟩,
  ⟨4, 5, game46, [0, 1, 2, 3, 7, 6, 9, 8], proof46⟩,
  ⟨5, 6, game161, [0, 2, 3, 1, 8, 9, 4, 7], proof161⟩,
  ⟨6, 5, game45, [0, 1, 2, 3, 7, 4, 8, 9], proof45⟩,
  ⟨7, 5, game40, [0, 1, 3, 2, 9, 8, 4, 6], proof40⟩,
  ⟨8, 3, game57, [2, 7, 6, 1, 5, 4, 9], proof57⟩,
  ⟨9, 3, game57, [2, 7, 6, 1, 4, 5, 8], proof57⟩] (by decide +kernel)

def game382 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [1, 7, 8], [3, 9], [2, 5, 9], [3, 6, 10], [2, 8, 10], [4, 7, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof382 : Guarded game382 := Binary.certify game382 [
  ⟨0, 1, game107, [4, 7, 10, 9, 8, 2, 6, 3, 5], proof107⟩,
  ⟨1, 2, game85, [8, 7, 5, 6, 4, 3, 9, 10], proof85⟩,
  ⟨2, 3, game80, [6, 5, 1, 4, 9, 8, 10, 7], proof80⟩,
  ⟨3, 9, game200, [4, 5, 1, 6, 0, 2, 7, 8, 10], proof200⟩,
  ⟨4, 2, game108, [5, 1, 6, 8, 7, 3, 9, 10], proof108⟩,
  ⟨5, 2, game78, [8, 1, 7, 3, 9, 6, 4, 10], proof78⟩,
  ⟨6, 3, game354, [1, 5, 4, 8, 7, 2, 9, 10], proof354⟩,
  ⟨7, 2, game129, [8, 1, 5, 4, 6, 9, 3, 10], proof129⟩,
  ⟨8, 2, game80, [5, 1, 6, 4, 7, 3, 9, 10], proof80⟩,
  ⟨9, 3, game25, [6, 5, 1, 4, 2, 7, 8, 10], proof25⟩,
  ⟨10, 3, game81, [6, 1, 5, 4, 8, 2, 7, 9], proof81⟩] (by decide +kernel)

def game383 : Targets := [[0, 1, 2], [3, 4, 5], [0, 6, 7], [1, 4, 6, 8], [2, 5, 7, 9], [3, 8, 9], [5, 6, 10], [2, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof383 : Guarded game383 := Binary.certify game383 [
  ⟨0, 2, game152, [9, 8, 3, 1, 6, 4, 10, 5, 7], proof152⟩,
  ⟨1, 2, game244, [0, 7, 6, 9, 3, 8, 10, 5, 4], proof244⟩,
  ⟨2, 5, game207, [3, 9, 8, 7, 6, 0, 4, 1, 10], proof207⟩,
  ⟨3, 2, game258, [0, 7, 6, 9, 8, 1, 4, 10, 5], proof258⟩,
  ⟨4, 2, game103, [0, 7, 6, 9, 8, 3, 1, 10, 5], proof103⟩,
  ⟨5, 2, game207, [0, 7, 6, 9, 8, 3, 1, 4, 10], proof207⟩,
  ⟨6, 2, game286, [0, 7, 10, 5, 1, 8, 4, 9, 3], proof286⟩,
  ⟨7, 2, game152, [9, 8, 3, 1, 6, 4, 10, 5, 0], proof152⟩,
  ⟨8, 2, game287, [0, 7, 6, 9, 3, 1, 4, 10, 5], proof287⟩,
  ⟨9, 2, game254, [0, 7, 6, 1, 8, 4, 10, 5, 3], proof254⟩,
  ⟨10, 2, game297, [0, 7, 6, 9, 8, 3, 1, 4, 5], proof297⟩] (by decide +kernel)

end Cube5.Pattern

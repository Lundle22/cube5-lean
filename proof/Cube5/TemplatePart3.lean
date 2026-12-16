import Cube5.TemplatePart2

namespace Cube5.Pattern

def game96 : Targets := [[0, 1, 2, 3], [1, 4, 5], [2, 6, 7], [3, 5, 7, 9], [6, 8, 9], [5, 10], [3, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof96 : Guarded game96 := Binary.certify game96 [
  ⟨0, 3, game12, [2, 7, 6, 8, 9, 1, 4, 5, 10], proof12⟩,
  ⟨1, 5, game36, [0, 2, 3, 7, 6, 10, 8, 9], proof36⟩,
  ⟨2, 3, game28, [1, 4, 5, 8, 9, 6, 10, 7], proof28⟩,
  ⟨3, 5, game7, [0, 1, 2, 10, 8, 7, 6, 9], proof7⟩,
  ⟨4, 5, game37, [0, 1, 2, 3, 7, 6, 10, 8, 9], proof37⟩,
  ⟨5, 10, game60, [4, 1, 8, 6, 9, 0, 2, 3, 7], proof60⟩,
  ⟨6, 3, game30, [2, 7, 8, 9, 1, 4, 5, 10], proof30⟩,
  ⟨7, 3, game28, [1, 4, 5, 8, 9, 6, 10, 2], proof28⟩,
  ⟨8, 3, game28, [1, 4, 5, 2, 7, 6, 10, 9], proof28⟩,
  ⟨9, 3, game28, [1, 4, 5, 2, 7, 6, 10, 8], proof28⟩,
  ⟨10, 5, game40, [0, 1, 2, 3, 7, 6, 9, 8], proof40⟩] (by decide +kernel)

def game97 : Targets := [[0, 1, 2], [1, 3, 4], [2, 5, 6], [4, 6, 7], [2, 4, 8]]
set_option maxHeartbeats 5000000 in
theorem proof97 : Guarded game97 := Binary.certify game97 [
  ⟨0, 2, game4, [1, 3, 4, 6, 7], proof4⟩,
  ⟨1, 2, game2, [6, 7, 4, 3], proof2⟩,
  ⟨2, 4, game3, [0, 1, 5, 6], proof3⟩,
  ⟨3, 2, game2, [6, 7, 4, 1], proof2⟩,
  ⟨4, 2, game3, [1, 3, 6, 7], proof3⟩,
  ⟨5, 2, game4, [1, 3, 4, 6, 7], proof4⟩,
  ⟨6, 2, game2, [1, 3, 4, 7], proof2⟩,
  ⟨7, 2, game2, [1, 3, 4, 6], proof2⟩,
  ⟨8, 2, game4, [1, 3, 4, 6, 7], proof4⟩] (by decide +kernel)

def game98 : Targets := [[0, 1, 2], [3, 4, 5], [2, 7], [4, 6, 7], [2, 5, 8]]
set_option maxHeartbeats 5000000 in
theorem proof98 : Guarded game98 := Binary.certify game98 [
  ⟨0, 2, game4, [3, 5, 4, 6, 7], proof4⟩,
  ⟨1, 2, game4, [3, 5, 4, 6, 7], proof4⟩,
  ⟨2, 7, game27, [0, 1, 3, 4, 5, 8], proof27⟩,
  ⟨3, 2, game2, [6, 7, 4, 5], proof2⟩,
  ⟨4, 2, game3, [3, 5, 6, 7], proof3⟩,
  ⟨5, 2, game2, [6, 7, 4, 3], proof2⟩,
  ⟨6, 2, game2, [3, 5, 4, 7], proof2⟩,
  ⟨7, 2, game2, [3, 5, 4, 6], proof2⟩,
  ⟨8, 2, game4, [3, 5, 4, 6, 7], proof4⟩] (by decide +kernel)

def game99 : Targets := [[0, 1, 2], [3, 4, 5, 6], [2, 4, 7], [5, 8], [2, 6, 8]]
set_option maxHeartbeats 5000000 in
theorem proof99 : Guarded game99 := Binary.certify game99 [
  ⟨0, 2, game14, [3, 4, 6, 5, 8], proof14⟩,
  ⟨1, 2, game14, [3, 4, 6, 5, 8], proof14⟩,
  ⟨2, 5, game29, [0, 1, 4, 7, 6, 8], proof29⟩,
  ⟨3, 2, game2, [4, 6, 5, 8], proof2⟩,
  ⟨4, 2, game2, [3, 6, 5, 8], proof2⟩,
  ⟨5, 8, game8, [0, 1, 2, 3, 6, 4, 7], proof8⟩,
  ⟨6, 2, game2, [3, 4, 5, 8], proof2⟩,
  ⟨7, 2, game14, [3, 4, 6, 5, 8], proof14⟩,
  ⟨8, 5, game74, [0, 1, 2, 4, 7, 6], proof74⟩] (by decide +kernel)

def game100 : Targets := [[0, 1, 2, 3], [3, 5], [2, 4, 5], [3, 6, 7], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof100 : Guarded game100 := Binary.certify game100 [
  ⟨0, 3, game4, [2, 4, 5, 7, 8], proof4⟩,
  ⟨1, 3, game4, [2, 4, 5, 7, 8], proof4⟩,
  ⟨2, 3, game2, [7, 8, 5, 4], proof2⟩,
  ⟨3, 5, game9, [6, 7, 0, 1, 2], proof9⟩,
  ⟨4, 3, game2, [7, 8, 5, 2], proof2⟩,
  ⟨5, 3, game3, [2, 4, 7, 8], proof3⟩,
  ⟨6, 3, game4, [2, 4, 5, 7, 8], proof4⟩,
  ⟨7, 3, game2, [2, 4, 5, 8], proof2⟩,
  ⟨8, 3, game2, [2, 4, 5, 7], proof2⟩] (by decide +kernel)

def game101 : Targets := [[0, 1, 2, 3], [1, 4, 5], [5, 6, 7], [3, 7, 9], [8, 9], [3, 5, 10], [2, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof101 : Guarded game101 := Binary.certify game101 [
  ⟨0, 3, game12, [1, 4, 5, 6, 7, 2, 10, 8, 9], proof12⟩,
  ⟨1, 3, game28, [2, 10, 8, 6, 7, 5, 9, 4], proof28⟩,
  ⟨2, 8, game97, [0, 1, 3, 4, 5, 9, 7, 6, 10], proof97⟩,
  ⟨3, 9, game98, [6, 7, 5, 0, 2, 1, 8, 10, 4], proof98⟩,
  ⟨4, 3, game28, [2, 10, 8, 6, 7, 5, 9, 1], proof28⟩,
  ⟨5, 3, game30, [1, 4, 6, 7, 2, 10, 8, 9], proof30⟩,
  ⟨6, 3, game28, [1, 4, 5, 2, 10, 8, 7, 9], proof28⟩,
  ⟨7, 3, game28, [1, 4, 5, 2, 10, 8, 6, 9], proof28⟩,
  ⟨8, 9, game99, [6, 7, 5, 0, 1, 2, 3, 4, 10], proof99⟩,
  ⟨9, 8, game70, [0, 2, 1, 3, 4, 5, 6, 7, 10], proof70⟩,
  ⟨10, 8, game100, [0, 2, 1, 3, 4, 5, 9, 7, 6], proof100⟩] (by decide +kernel)

def game102 : Targets := [[0, 1], [2, 3, 4], [3, 5, 6], [1, 6, 8], [4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof102 : Guarded game102 := Binary.certify game102 [
  ⟨0, 1, game8, [5, 6, 3, 7, 8, 4, 2], proof8⟩,
  ⟨1, 0, game38, [2, 3, 4, 5, 6, 7, 8], proof38⟩,
  ⟨2, 1, game50, [5, 6, 3, 7, 8, 4], proof50⟩,
  ⟨3, 1, game27, [5, 6, 7, 8, 4, 2], proof27⟩,
  ⟨4, 1, game27, [7, 8, 5, 6, 3, 2], proof27⟩,
  ⟨5, 1, game6, [7, 8, 4, 6, 3, 2], proof6⟩,
  ⟨6, 1, game6, [7, 8, 4, 5, 3, 2], proof6⟩,
  ⟨7, 1, game6, [5, 6, 3, 8, 4, 2], proof6⟩,
  ⟨8, 1, game6, [5, 6, 3, 7, 4, 2], proof6⟩] (by decide +kernel)

def game103 : Targets := [[0, 1, 2], [3, 4, 5], [2, 4, 6], [5, 8], [2, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof103 : Guarded game103 := Binary.certify game103 [
  ⟨0, 2, game2, [3, 4, 5, 8], proof2⟩,
  ⟨1, 2, game2, [3, 4, 5, 8], proof2⟩,
  ⟨2, 5, game29, [0, 1, 4, 6, 7, 8], proof29⟩,
  ⟨3, 4, game6, [0, 1, 2, 5, 8, 7], proof6⟩,
  ⟨4, 5, game74, [0, 1, 2, 7, 8, 6], proof74⟩,
  ⟨5, 8, game6, [0, 1, 2, 3, 4, 6], proof6⟩,
  ⟨6, 2, game2, [3, 4, 5, 8], proof2⟩,
  ⟨7, 2, game2, [3, 4, 5, 8], proof2⟩,
  ⟨8, 5, game74, [0, 1, 2, 4, 6, 7], proof74⟩] (by decide +kernel)

def game104 : Targets := [[0, 1], [2, 3], [4, 5], [6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof104 : Guarded game104 := Binary.certify game104 [
  ⟨0, 1, game29, [2, 3, 4, 5, 6, 7], proof29⟩,
  ⟨1, 0, game29, [2, 3, 4, 5, 6, 7], proof29⟩,
  ⟨2, 3, game29, [0, 1, 4, 5, 6, 7], proof29⟩,
  ⟨3, 2, game29, [0, 1, 4, 5, 6, 7], proof29⟩,
  ⟨4, 5, game29, [0, 1, 2, 3, 6, 7], proof29⟩,
  ⟨5, 4, game29, [0, 1, 2, 3, 6, 7], proof29⟩,
  ⟨6, 7, game29, [0, 1, 2, 3, 4, 5], proof29⟩,
  ⟨7, 6, game29, [0, 1, 2, 3, 4, 5], proof29⟩] (by decide +kernel)

def game105 : Targets := [[0, 1, 2, 3], [1, 4, 5], [5, 6, 7], [2, 8], [3, 7, 9], [3, 5, 8, 10], [9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof105 : Guarded game105 := Binary.certify game105 [
  ⟨0, 3, game94, [2, 8, 9, 10, 1, 4, 5, 6, 7], proof94⟩,
  ⟨1, 3, game30, [2, 8, 9, 10, 6, 7, 5, 4], proof30⟩,
  ⟨2, 8, game102, [10, 9, 4, 1, 5, 0, 3, 6, 7], proof102⟩,
  ⟨3, 9, game103, [6, 7, 5, 0, 1, 2, 4, 10, 8], proof103⟩,
  ⟨4, 3, game30, [2, 8, 9, 10, 6, 7, 5, 1], proof30⟩,
  ⟨5, 3, game104, [1, 4, 2, 8, 6, 7, 9, 10], proof104⟩,
  ⟨6, 3, game30, [2, 8, 9, 10, 1, 4, 5, 7], proof30⟩,
  ⟨7, 3, game30, [2, 8, 9, 10, 1, 4, 5, 6], proof30⟩,
  ⟨8, 2, game75, [1, 4, 5, 6, 7, 9, 10, 3], proof75⟩,
  ⟨9, 10, game39, [8, 2, 4, 5, 1, 6, 7, 0, 3], proof39⟩,
  ⟨10, 9, game99, [6, 7, 5, 0, 1, 2, 3, 4, 8], proof99⟩] (by decide +kernel)

def game106 : Targets := [[0, 1, 2, 3], [3, 6], [4, 5, 6], [1, 7, 8], [2, 5, 9], [2, 6, 8, 10], [7, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof106 : Guarded game106 := Binary.certify game106 [
  ⟨0, 2, game12, [1, 8, 7, 9, 10, 4, 5, 6, 3], proof12⟩,
  ⟨1, 2, game28, [4, 5, 6, 9, 10, 7, 3, 8], proof28⟩,
  ⟨2, 6, game7, [0, 3, 1, 5, 9, 8, 7, 10], proof7⟩,
  ⟨3, 6, game36, [0, 1, 2, 8, 7, 5, 9, 10], proof36⟩,
  ⟨4, 6, game37, [0, 3, 1, 2, 8, 7, 5, 9, 10], proof37⟩,
  ⟨5, 6, game40, [0, 3, 1, 2, 8, 7, 10, 9], proof40⟩,
  ⟨6, 3, game84, [4, 5, 1, 7, 8, 9, 2, 10], proof84⟩,
  ⟨7, 2, game30, [1, 8, 9, 10, 4, 5, 6, 3], proof30⟩,
  ⟨8, 2, game28, [4, 5, 6, 9, 10, 7, 3, 1], proof28⟩,
  ⟨9, 2, game28, [1, 8, 7, 4, 5, 6, 10, 3], proof28⟩,
  ⟨10, 2, game28, [1, 8, 7, 4, 5, 6, 9, 3], proof28⟩] (by decide +kernel)

def game107 : Targets := [[0, 1, 2, 3], [2, 4, 5], [3, 7], [2, 6, 7], [3, 5, 8]]
set_option maxHeartbeats 5000000 in
theorem proof107 : Guarded game107 := Binary.certify game107 [
  ⟨0, 2, game2, [5, 8, 3, 7], proof2⟩,
  ⟨1, 2, game2, [5, 8, 3, 7], proof2⟩,
  ⟨2, 3, game3, [4, 5, 6, 7], proof3⟩,
  ⟨3, 7, game6, [0, 1, 2, 8, 5, 4], proof6⟩,
  ⟨4, 2, game2, [5, 8, 3, 7], proof2⟩,
  ⟨5, 3, game2, [6, 7, 2, 4], proof2⟩,
  ⟨6, 2, game2, [5, 8, 3, 7], proof2⟩,
  ⟨7, 3, game2, [4, 5, 2, 6], proof2⟩,
  ⟨8, 3, game4, [4, 5, 2, 6, 7], proof4⟩] (by decide +kernel)

def game108 : Targets := [[0, 1, 2], [1, 3, 4], [5, 6], [2, 5, 7], [4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof108 : Guarded game108 := Binary.certify game108 [
  ⟨0, 1, game22, [2, 7, 5, 4, 6], proof22⟩,
  ⟨1, 5, game27, [0, 2, 6, 7, 4, 3], proof27⟩,
  ⟨2, 5, game6, [6, 7, 4, 0, 1, 3], proof6⟩,
  ⟨3, 1, game22, [2, 7, 5, 4, 6], proof22⟩,
  ⟨4, 5, game27, [6, 7, 0, 2, 1, 3], proof27⟩,
  ⟨5, 6, game6, [3, 4, 1, 7, 2, 0], proof6⟩,
  ⟨6, 5, game6, [0, 2, 1, 7, 4, 3], proof6⟩,
  ⟨7, 5, game6, [0, 2, 1, 6, 4, 3], proof6⟩] (by decide +kernel)

def game109 : Targets := [[0, 1, 2, 3], [1, 4, 5], [3, 7], [5, 6, 7], [8, 9], [2, 8, 10], [3, 5, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof109 : Guarded game109 := Binary.certify game109 [
  ⟨0, 3, game12, [1, 4, 5, 6, 7, 2, 10, 8, 9], proof12⟩,
  ⟨1, 3, game28, [2, 10, 8, 6, 7, 5, 9, 4], proof28⟩,
  ⟨2, 8, game107, [9, 10, 5, 3, 4, 1, 6, 7, 0], proof107⟩,
  ⟨3, 7, game108, [0, 1, 2, 4, 5, 8, 9, 10], proof108⟩,
  ⟨4, 3, game28, [2, 10, 8, 6, 7, 5, 9, 1], proof28⟩,
  ⟨5, 3, game30, [1, 4, 6, 7, 2, 10, 8, 9], proof30⟩,
  ⟨6, 3, game28, [1, 4, 5, 2, 10, 8, 7, 9], proof28⟩,
  ⟨7, 3, game28, [1, 4, 5, 2, 10, 8, 6, 9], proof28⟩,
  ⟨8, 9, game39, [10, 2, 4, 5, 1, 6, 7, 0, 3], proof39⟩,
  ⟨9, 8, game70, [0, 2, 1, 3, 4, 5, 6, 7, 10], proof70⟩,
  ⟨10, 8, game70, [0, 2, 1, 3, 4, 5, 6, 7, 9], proof70⟩] (by decide +kernel)

def game110 : Targets := [[0, 1, 2, 3], [0, 4, 5, 6], [1, 7, 8], [3, 6, 7, 9], [2, 5, 8, 10], [4, 9, 10], [5, 7, 11], [2, 9, 11], [6, 8, 12], [3, 10, 12]]
set_option maxHeartbeats 5000000 in
theorem proof110 : Guarded game110 := Binary.certify game110 [
  ⟨0, 2, game95, [1, 7, 8, 11, 5, 10, 12, 3, 4, 9, 6], proof95⟩,
  ⟨1, 2, game96, [0, 5, 4, 6, 11, 7, 10, 9, 12, 3, 8], proof96⟩,
  ⟨2, 3, game101, [0, 6, 4, 5, 12, 8, 1, 7, 9, 11, 10], proof101⟩,
  ⟨3, 2, game101, [0, 5, 4, 6, 11, 7, 1, 8, 10, 12, 9], proof101⟩,
  ⟨4, 5, game96, [0, 2, 1, 3, 11, 9, 8, 7, 12, 6, 10], proof96⟩,
  ⟨5, 6, game101, [0, 3, 1, 2, 12, 10, 4, 9, 7, 11, 8], proof101⟩,
  ⟨6, 5, game101, [0, 2, 1, 3, 11, 9, 4, 10, 8, 12, 7], proof101⟩,
  ⟨7, 6, game105, [0, 3, 1, 2, 12, 10, 4, 9, 8, 11, 5], proof105⟩,
  ⟨8, 5, game105, [0, 2, 1, 3, 11, 9, 4, 10, 7, 12, 6], proof105⟩,
  ⟨9, 3, game105, [0, 6, 4, 5, 12, 8, 1, 7, 10, 11, 2], proof105⟩,
  ⟨10, 2, game105, [0, 5, 4, 6, 11, 7, 1, 8, 9, 12, 3], proof105⟩,
  ⟨11, 2, game106, [0, 4, 6, 5, 1, 8, 7, 10, 9, 12, 3], proof106⟩,
  ⟨12, 2, game109, [0, 5, 4, 6, 11, 7, 1, 8, 10, 3, 9], proof109⟩] (by decide +kernel)

def game111 : Targets := [[0, 1, 2], [0, 3, 4, 5], [1, 6, 7], [3, 6, 8], [5, 7, 8], [4, 7, 9], [2, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof111 : Guarded game111 := Binary.certify game111 [
  ⟨0, 7, game7, [4, 5, 3, 1, 2, 6, 8, 9], proof7⟩,
  ⟨1, 7, game40, [4, 5, 3, 0, 6, 8, 9, 2], proof40⟩,
  ⟨2, 7, game45, [4, 5, 0, 3, 1, 9, 8, 6], proof45⟩,
  ⟨3, 7, game7, [4, 5, 0, 6, 8, 1, 2, 9], proof7⟩,
  ⟨4, 7, game36, [1, 0, 2, 5, 3, 9, 8, 6], proof36⟩,
  ⟨5, 7, game36, [1, 0, 2, 4, 3, 9, 8, 6], proof36⟩,
  ⟨6, 7, game40, [4, 5, 0, 3, 1, 2, 9, 8], proof40⟩,
  ⟨7, 8, game45, [3, 5, 4, 0, 9, 6, 1, 2], proof45⟩,
  ⟨8, 7, game45, [4, 5, 3, 0, 6, 9, 2, 1], proof45⟩,
  ⟨9, 7, game46, [4, 5, 0, 3, 1, 2, 6, 8], proof46⟩] (by decide +kernel)

def game112 : Targets := [[0, 1, 2], [3, 4, 5], [0, 3, 6], [1, 4, 7], [2, 5, 8], [6, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof112 : Guarded game112 := Binary.certify game112 [
  ⟨0, 1, game38, [2, 5, 8, 4, 3, 7, 6], proof38⟩,
  ⟨1, 0, game38, [2, 5, 8, 3, 4, 6, 7], proof38⟩,
  ⟨2, 0, game38, [1, 4, 7, 3, 5, 6, 8], proof38⟩,
  ⟨3, 0, game38, [6, 7, 8, 1, 4, 2, 5], proof38⟩,
  ⟨4, 1, game38, [7, 6, 8, 0, 3, 2, 5], proof38⟩,
  ⟨5, 2, game38, [8, 6, 7, 0, 3, 1, 4], proof38⟩,
  ⟨6, 0, game38, [3, 4, 5, 1, 7, 2, 8], proof38⟩,
  ⟨7, 1, game38, [4, 3, 5, 0, 6, 2, 8], proof38⟩,
  ⟨8, 2, game38, [5, 3, 4, 0, 6, 1, 7], proof38⟩] (by decide +kernel)

def game113 : Targets := [[0, 1, 2, 3], [2, 4, 5, 6], [3, 7], [6, 8]]
set_option maxHeartbeats 5000000 in
theorem proof113 : Guarded game113 := Binary.certify game113 [
  ⟨0, 2, game3, [3, 7, 6, 8], proof3⟩,
  ⟨1, 2, game3, [3, 7, 6, 8], proof3⟩,
  ⟨2, 3, game2, [4, 5, 6, 8], proof2⟩,
  ⟨3, 7, game16, [0, 1, 2, 4, 5, 6, 8], proof16⟩,
  ⟨4, 2, game3, [3, 7, 6, 8], proof3⟩,
  ⟨5, 2, game3, [3, 7, 6, 8], proof3⟩,
  ⟨6, 8, game16, [4, 5, 2, 0, 1, 3, 7], proof16⟩,
  ⟨7, 3, game14, [2, 4, 5, 6, 8], proof14⟩,
  ⟨8, 6, game14, [0, 1, 2, 3, 7], proof14⟩] (by decide +kernel)

def game114 : Targets := [[0, 1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 8], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof114 : Guarded game114 := Binary.certify game114 [
  ⟨0, 5, game2, [1, 2, 3, 8], proof2⟩,
  ⟨1, 5, game2, [0, 2, 3, 8], proof2⟩,
  ⟨2, 5, game2, [0, 1, 3, 8], proof2⟩,
  ⟨3, 8, game21, [0, 1, 2, 4, 5, 6], proof21⟩,
  ⟨4, 5, game14, [0, 1, 2, 3, 8], proof14⟩,
  ⟨5, 3, game29, [1, 4, 2, 6, 7, 8], proof29⟩,
  ⟨6, 5, game14, [0, 1, 2, 3, 8], proof14⟩,
  ⟨7, 5, game14, [0, 1, 2, 3, 8], proof14⟩,
  ⟨8, 3, game74, [1, 4, 5, 2, 6, 7], proof74⟩] (by decide +kernel)

def game115 : Targets := [[0, 1, 2], [1, 3, 4, 5], [3, 6, 7, 8], [2, 6, 9], [2, 5, 7, 10], [8, 10], [4, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof115 : Guarded game115 := Binary.certify game115 [
  ⟨0, 2, game64, [1, 5, 3, 4, 6, 7, 8, 9, 10], proof64⟩,
  ⟨1, 2, game40, [6, 7, 3, 8, 5, 4, 9, 10], proof40⟩,
  ⟨2, 10, game113, [4, 5, 3, 1, 7, 8, 6, 0, 9], proof113⟩,
  ⟨3, 2, game34, [1, 5, 4, 6, 7, 8, 9, 10], proof34⟩,
  ⟨4, 10, game37, [7, 8, 3, 6, 5, 1, 9, 2, 0], proof37⟩,
  ⟨5, 2, game40, [6, 7, 3, 8, 1, 4, 9, 10], proof40⟩,
  ⟨6, 2, game46, [1, 5, 3, 4, 7, 8, 9, 10], proof46⟩,
  ⟨7, 2, game46, [1, 5, 3, 4, 6, 8, 9, 10], proof46⟩,
  ⟨8, 10, game37, [4, 5, 1, 3, 0, 2, 7, 6, 9], proof37⟩,
  ⟨9, 10, game64, [4, 5, 3, 1, 7, 8, 6, 0, 2], proof64⟩,
  ⟨10, 8, game114, [3, 1, 5, 4, 0, 2, 7, 6, 9], proof114⟩] (by decide +kernel)

def game116 : Targets := [[0, 1], [2, 3], [1, 4, 5, 6], [6, 8], [3, 5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof116 : Guarded game116 := Binary.certify game116 [
  ⟨0, 1, game23, [5, 7, 3, 8, 2, 6], proof23⟩,
  ⟨1, 0, game55, [2, 3, 4, 5, 6, 7, 8], proof55⟩,
  ⟨2, 3, game23, [4, 5, 1, 6, 0, 8], proof23⟩,
  ⟨3, 2, game55, [0, 1, 7, 5, 8, 4, 6], proof55⟩,
  ⟨4, 1, game23, [5, 7, 3, 8, 2, 6], proof23⟩,
  ⟨5, 6, game27, [0, 1, 7, 8, 3, 2], proof27⟩,
  ⟨6, 8, game27, [2, 3, 4, 5, 1, 0], proof27⟩,
  ⟨7, 3, game23, [4, 5, 1, 6, 0, 8], proof23⟩,
  ⟨8, 6, game27, [0, 1, 5, 7, 3, 2], proof27⟩] (by decide +kernel)

def game117 : Targets := [[0, 1], [2, 3, 4], [5, 6], [4, 6, 8], [1, 7, 8, 9], [3, 5, 7, 10], [4, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof117 : Guarded game117 := Binary.certify game117 [
  ⟨0, 1, game114, [7, 3, 10, 5, 2, 4, 9, 8, 6], proof114⟩,
  ⟨1, 0, game58, [2, 3, 4, 5, 6, 7, 8, 9, 10], proof58⟩,
  ⟨2, 4, game113, [3, 10, 7, 5, 8, 9, 1, 6, 0], proof113⟩,
  ⟨3, 4, game45, [8, 9, 1, 7, 0, 6, 5, 10], proof45⟩,
  ⟨4, 6, game116, [0, 1, 2, 3, 8, 7, 9, 5, 10], proof116⟩,
  ⟨5, 6, game60, [0, 1, 2, 3, 4, 8, 7, 9, 10], proof60⟩,
  ⟨6, 5, game79, [2, 3, 4, 0, 1, 7, 9, 8, 10], proof79⟩,
  ⟨7, 4, game28, [3, 10, 5, 8, 9, 1, 6, 0], proof28⟩,
  ⟨8, 4, game45, [3, 10, 5, 7, 6, 0, 1, 9], proof45⟩,
  ⟨9, 4, game45, [3, 10, 5, 7, 6, 0, 1, 8], proof45⟩,
  ⟨10, 4, game45, [8, 9, 1, 7, 0, 6, 5, 3], proof45⟩] (by decide +kernel)

def game118 : Targets := [[0, 1, 2], [3, 4, 5], [1, 6, 7], [2, 5, 7, 9], [4, 8, 9], [5, 6, 10], [2, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof118 : Guarded game118 := Binary.certify game118 [
  ⟨0, 2, game13, [1, 7, 6, 8, 9, 4, 10, 5, 3], proof13⟩,
  ⟨1, 2, game7, [8, 9, 4, 7, 6, 3, 5, 10], proof7⟩,
  ⟨2, 5, game28, [4, 9, 8, 6, 7, 1, 10, 0], proof28⟩,
  ⟨3, 2, game34, [1, 7, 6, 8, 9, 4, 10, 5], proof34⟩,
  ⟨4, 2, game31, [8, 9, 1, 7, 6, 3, 5, 10], proof31⟩,
  ⟨5, 2, game28, [1, 7, 6, 8, 9, 4, 10, 3], proof28⟩,
  ⟨6, 2, game31, [1, 7, 8, 9, 4, 10, 5, 3], proof31⟩,
  ⟨7, 2, game7, [8, 9, 4, 1, 6, 3, 5, 10], proof7⟩,
  ⟨8, 2, game7, [1, 7, 6, 9, 4, 10, 5, 3], proof7⟩,
  ⟨9, 2, game7, [1, 7, 6, 8, 4, 10, 5, 3], proof7⟩,
  ⟨10, 2, game34, [8, 9, 4, 1, 7, 6, 3, 5], proof34⟩] (by decide +kernel)

def game119 : Targets := [[0, 1, 2, 3], [1, 4, 5], [2, 6, 7], [5, 9], [3, 8, 9], [2, 5, 10], [7, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof119 : Guarded game119 := Binary.certify game119 [
  ⟨0, 2, game34, [7, 10, 8, 1, 4, 5, 3, 9], proof34⟩,
  ⟨1, 5, game36, [0, 2, 3, 6, 7, 9, 8, 10], proof36⟩,
  ⟨2, 5, game7, [0, 1, 3, 6, 7, 9, 8, 10], proof7⟩,
  ⟨3, 5, game7, [0, 1, 2, 9, 8, 6, 7, 10], proof7⟩,
  ⟨4, 5, game37, [0, 1, 2, 3, 6, 7, 9, 8, 10], proof37⟩,
  ⟨5, 9, game61, [0, 3, 1, 2, 4, 8, 7, 10, 6], proof61⟩,
  ⟨6, 2, game34, [7, 10, 8, 1, 4, 5, 3, 9], proof34⟩,
  ⟨7, 5, game45, [0, 1, 2, 3, 6, 10, 8, 9], proof45⟩,
  ⟨8, 5, game45, [0, 1, 3, 2, 9, 10, 7, 6], proof45⟩,
  ⟨9, 5, game40, [0, 1, 2, 3, 6, 7, 10, 8], proof40⟩,
  ⟨10, 5, game46, [0, 1, 2, 3, 6, 7, 9, 8], proof46⟩] (by decide +kernel)

def game120 : Targets := [[0, 1], [2, 3, 4], [4, 7], [5, 6, 7], [1, 3, 6, 8]]
set_option maxHeartbeats 5000000 in
theorem proof120 : Guarded game120 := Binary.certify game120 [
  ⟨0, 1, game50, [2, 3, 4, 5, 6, 7], proof50⟩,
  ⟨1, 0, game38, [8, 3, 6, 2, 4, 5, 7], proof38⟩,
  ⟨2, 3, game27, [0, 1, 5, 6, 7, 4], proof27⟩,
  ⟨3, 4, game6, [5, 7, 6, 0, 1, 8], proof6⟩,
  ⟨4, 7, game23, [6, 8, 1, 3, 0, 2], proof23⟩,
  ⟨5, 4, game23, [3, 8, 1, 6, 0, 7], proof23⟩,
  ⟨6, 4, game27, [5, 7, 3, 8, 1, 0], proof27⟩,
  ⟨7, 4, game23, [3, 8, 1, 6, 0, 5], proof23⟩,
  ⟨8, 1, game50, [2, 3, 4, 5, 6, 7], proof50⟩] (by decide +kernel)

def game121 : Targets := [[0, 1, 2, 3], [2, 4, 5], [5, 7], [3, 6, 7], [3, 5, 8]]
set_option maxHeartbeats 5000000 in
theorem proof121 : Guarded game121 := Binary.certify game121 [
  ⟨0, 3, game2, [2, 4, 5, 7], proof2⟩,
  ⟨1, 3, game2, [2, 4, 5, 7], proof2⟩,
  ⟨2, 5, game4, [0, 1, 3, 6, 7], proof4⟩,
  ⟨3, 5, game9, [6, 7, 0, 1, 2], proof9⟩,
  ⟨4, 5, game18, [0, 1, 2, 3, 6, 7], proof18⟩,
  ⟨5, 7, game23, [0, 1, 2, 3, 4, 8], proof23⟩,
  ⟨6, 3, game2, [2, 4, 5, 7], proof2⟩,
  ⟨7, 5, game14, [0, 1, 2, 3, 6], proof14⟩,
  ⟨8, 3, game2, [2, 4, 5, 7], proof2⟩] (by decide +kernel)

def game122 : Targets := [[0, 1, 2, 3], [1, 4, 5], [2, 6, 7], [2, 5, 9], [8, 9], [5, 7, 10], [3, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof122 : Guarded game122 := Binary.certify game122 [
  ⟨0, 2, game7, [1, 4, 5, 9, 8, 7, 10, 3], proof7⟩,
  ⟨1, 5, game7, [6, 7, 2, 9, 8, 0, 3, 10], proof7⟩,
  ⟨2, 5, game31, [6, 7, 0, 1, 3, 9, 8, 10], proof31⟩,
  ⟨3, 8, game97, [0, 1, 2, 4, 5, 6, 7, 10, 9], proof97⟩,
  ⟨4, 5, game20, [6, 7, 2, 0, 1, 3, 9, 8, 10], proof20⟩,
  ⟨5, 9, game120, [4, 1, 6, 2, 7, 8, 3, 10, 0], proof120⟩,
  ⟨6, 2, game7, [1, 4, 5, 9, 8, 7, 10, 3], proof7⟩,
  ⟨7, 5, game45, [0, 1, 2, 3, 6, 9, 8, 10], proof45⟩,
  ⟨8, 9, game51, [4, 1, 5, 6, 2, 7, 0, 3, 10], proof51⟩,
  ⟨9, 8, game100, [0, 3, 1, 2, 4, 5, 6, 7, 10], proof100⟩,
  ⟨10, 8, game121, [0, 3, 1, 2, 4, 5, 6, 7, 9], proof121⟩] (by decide +kernel)

def game123 : Targets := [[0, 1, 2, 3], [4, 5, 6], [3, 5, 8], [1, 7, 8], [2, 5, 9], [3, 6, 10], [7, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof123 : Guarded game123 := Binary.certify game123 [
  ⟨0, 3, game13, [1, 8, 7, 4, 6, 5, 10, 9, 2], proof13⟩,
  ⟨1, 3, game7, [4, 6, 5, 8, 7, 2, 9, 10], proof7⟩,
  ⟨2, 3, game34, [1, 8, 7, 4, 6, 5, 10, 9], proof34⟩,
  ⟨3, 5, game7, [0, 2, 1, 6, 10, 8, 7, 9], proof7⟩,
  ⟨4, 3, game7, [1, 8, 7, 6, 5, 10, 9, 2], proof7⟩,
  ⟨5, 3, game31, [4, 6, 1, 8, 7, 2, 9, 10], proof31⟩,
  ⟨6, 3, game7, [1, 8, 7, 4, 5, 10, 9, 2], proof7⟩,
  ⟨7, 3, game31, [1, 8, 4, 6, 5, 10, 9, 2], proof31⟩,
  ⟨8, 3, game7, [4, 6, 5, 1, 7, 2, 9, 10], proof7⟩,
  ⟨9, 3, game28, [1, 8, 7, 4, 6, 5, 10, 2], proof28⟩,
  ⟨10, 3, game34, [4, 6, 5, 1, 8, 7, 2, 9], proof34⟩] (by decide +kernel)

def game124 : Targets := [[0, 1, 2, 3], [2, 4, 5], [3, 6, 7], [3, 8], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof124 : Guarded game124 := Binary.certify game124 [
  ⟨0, 3, game4, [2, 4, 5, 7, 8], proof4⟩,
  ⟨1, 3, game4, [2, 4, 5, 7, 8], proof4⟩,
  ⟨2, 3, game2, [7, 8, 5, 4], proof2⟩,
  ⟨3, 8, game11, [6, 7, 0, 1, 2, 4, 5], proof11⟩,
  ⟨4, 3, game2, [7, 8, 5, 2], proof2⟩,
  ⟨5, 3, game3, [2, 4, 7, 8], proof3⟩,
  ⟨6, 3, game4, [2, 4, 5, 7, 8], proof4⟩,
  ⟨7, 3, game2, [2, 4, 5, 8], proof2⟩,
  ⟨8, 3, game2, [2, 4, 5, 7], proof2⟩] (by decide +kernel)

def game125 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [6, 8], [2, 7, 8], [3, 6, 7, 9], [3, 10], [5, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof125 : Guarded game125 := Binary.certify game125 [
  ⟨0, 3, game19, [9, 10, 5, 2, 7, 8, 1, 4, 6], proof19⟩,
  ⟨1, 3, game34, [9, 10, 5, 2, 7, 8, 4, 6], proof34⟩,
  ⟨2, 6, game53, [7, 8, 0, 1, 3, 5, 9, 10], proof53⟩,
  ⟨3, 10, game124, [4, 5, 1, 6, 0, 2, 9, 7, 8], proof124⟩,
  ⟨4, 3, game34, [9, 10, 5, 2, 7, 8, 1, 6], proof34⟩,
  ⟨5, 3, game53, [9, 10, 1, 4, 6, 2, 7, 8], proof53⟩,
  ⟨6, 8, game124, [0, 2, 1, 3, 4, 5, 7, 9, 10], proof124⟩,
  ⟨7, 6, game67, [5, 9, 10, 0, 1, 2, 3, 8], proof67⟩,
  ⟨8, 6, game67, [5, 9, 10, 0, 1, 2, 3, 7], proof67⟩,
  ⟨9, 3, game67, [2, 7, 8, 1, 4, 5, 6, 10], proof67⟩,
  ⟨10, 3, game67, [2, 7, 8, 1, 4, 5, 6, 9], proof67⟩] (by decide +kernel)

def game126 : Targets := [[0, 1, 2], [3, 4, 5], [5, 8], [1, 6, 7, 8], [2, 5, 7, 9], [2, 10], [4, 6, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof126 : Guarded game126 := Binary.certify game126 [
  ⟨0, 2, game64, [9, 10, 6, 4, 1, 7, 8, 3, 5], proof64⟩,
  ⟨1, 2, game46, [9, 10, 4, 6, 3, 5, 7, 8], proof46⟩,
  ⟨2, 10, game79, [3, 4, 5, 0, 1, 6, 7, 8, 9], proof79⟩,
  ⟨3, 5, game64, [7, 8, 6, 1, 4, 9, 10, 0, 2], proof64⟩,
  ⟨4, 5, game46, [7, 8, 1, 6, 0, 2, 9, 10], proof46⟩,
  ⟨5, 8, game79, [0, 1, 2, 3, 4, 6, 9, 10, 7], proof79⟩,
  ⟨6, 2, game34, [9, 10, 4, 1, 7, 8, 3, 5], proof34⟩,
  ⟨7, 2, game46, [9, 10, 4, 6, 3, 5, 1, 8], proof46⟩,
  ⟨8, 5, game40, [4, 9, 6, 10, 7, 1, 0, 2], proof40⟩,
  ⟨9, 2, game40, [1, 7, 6, 8, 10, 4, 3, 5], proof40⟩,
  ⟨10, 2, game40, [1, 7, 6, 8, 9, 4, 3, 5], proof40⟩] (by decide +kernel)

def game127 : Targets := [[0, 1, 2], [3, 4, 5], [0, 6, 7, 8], [2, 5, 7, 9], [3, 6, 9, 10], [4, 7, 11], [1, 9, 11], [5, 8, 12], [2, 10, 12], [6, 11, 12]]
set_option maxHeartbeats 5000000 in
theorem proof127 : Guarded game127 := Binary.certify game127 [
  ⟨0, 2, game48, [10, 9, 3, 6, 1, 11, 5, 4, 8, 12, 7], proof48⟩,
  ⟨1, 11, game115, [4, 3, 5, 6, 10, 9, 8, 7, 0, 12, 2], proof115⟩,
  ⟨2, 11, game117, [1, 0, 4, 3, 5, 10, 12, 6, 8, 7, 9], proof117⟩,
  ⟨3, 5, game48, [8, 7, 0, 6, 4, 11, 2, 1, 10, 12, 9], proof48⟩,
  ⟨4, 11, game115, [1, 0, 2, 6, 8, 7, 10, 9, 3, 12, 5], proof115⟩,
  ⟨5, 11, game117, [4, 3, 1, 0, 2, 8, 12, 6, 10, 9, 7], proof117⟩,
  ⟨6, 11, game118, [1, 0, 2, 4, 3, 5, 8, 7, 10, 9, 12], proof118⟩,
  ⟨7, 2, game119, [10, 9, 6, 3, 1, 11, 0, 8, 5, 4, 12], proof119⟩,
  ⟨8, 2, game122, [10, 9, 6, 3, 1, 11, 0, 7, 5, 12, 4], proof122⟩,
  ⟨9, 5, game119, [8, 7, 6, 0, 4, 11, 3, 10, 2, 1, 12], proof119⟩,
  ⟨10, 2, game123, [0, 8, 7, 6, 1, 11, 9, 5, 12, 4, 3], proof123⟩,
  ⟨11, 12, game125, [8, 6, 0, 7, 10, 3, 9, 2, 1, 5, 4], proof125⟩,
  ⟨12, 11, game126, [1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10], proof126⟩] (by decide +kernel)

end Cube5.Pattern

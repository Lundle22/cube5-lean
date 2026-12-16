import Cube5.TemplatePart3

namespace Cube5.Pattern

def game128 : Targets := [[0, 1, 2], [3, 4, 5], [3, 6, 7, 8], [1, 6, 9], [2, 5, 8, 9], [2, 7, 10], [4, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof128 : Guarded game128 := Binary.certify game128 [
  ⟨0, 2, game37, [7, 8, 3, 6, 5, 4, 1, 9, 10], proof37⟩,
  ⟨1, 2, game40, [7, 8, 3, 6, 5, 4, 10, 9], proof40⟩,
  ⟨2, 9, game17, [0, 1, 4, 5, 3, 6, 8, 7, 10], proof17⟩,
  ⟨3, 2, game7, [7, 8, 6, 5, 4, 1, 9, 10], proof7⟩,
  ⟨4, 2, game45, [7, 8, 3, 6, 5, 10, 9, 1], proof45⟩,
  ⟨5, 2, game40, [7, 8, 6, 3, 1, 9, 10, 4], proof40⟩,
  ⟨6, 2, game7, [7, 8, 3, 1, 9, 5, 4, 10], proof7⟩,
  ⟨7, 2, game36, [1, 6, 9, 8, 3, 10, 4, 5], proof36⟩,
  ⟨8, 2, game36, [1, 6, 9, 7, 3, 10, 4, 5], proof36⟩,
  ⟨9, 2, game45, [7, 8, 6, 3, 1, 10, 4, 5], proof45⟩,
  ⟨10, 2, game46, [7, 8, 3, 6, 5, 4, 1, 9], proof46⟩] (by decide +kernel)

def game129 : Targets := [[0, 1], [1, 2, 3, 4], [5, 6], [3, 5, 7], [4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof129 : Guarded game129 := Binary.certify game129 [
  ⟨0, 1, game22, [3, 7, 5, 4, 6], proof22⟩,
  ⟨1, 0, game83, [2, 3, 4, 5, 6, 7], proof83⟩,
  ⟨2, 1, game22, [3, 7, 5, 4, 6], proof22⟩,
  ⟨3, 5, game6, [6, 7, 4, 0, 1, 2], proof6⟩,
  ⟨4, 5, game27, [6, 7, 2, 3, 1, 0], proof27⟩,
  ⟨5, 6, game23, [2, 4, 1, 3, 0, 7], proof23⟩,
  ⟨6, 5, game23, [2, 3, 1, 4, 0, 7], proof23⟩,
  ⟨7, 5, game23, [2, 3, 1, 4, 0, 6], proof23⟩] (by decide +kernel)

def game130 : Targets := [[0, 1, 2, 3], [1, 4, 5], [5, 7], [2, 6, 7], [8, 9], [3, 8, 10], [2, 5, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof130 : Guarded game130 := Binary.certify game130 [
  ⟨0, 2, game28, [1, 4, 5, 3, 10, 8, 7, 9], proof28⟩,
  ⟨1, 5, game7, [6, 7, 2, 9, 8, 0, 3, 10], proof7⟩,
  ⟨2, 5, game31, [6, 7, 0, 1, 3, 9, 8, 10], proof31⟩,
  ⟨3, 8, game107, [9, 10, 2, 5, 0, 1, 6, 7, 4], proof107⟩,
  ⟨4, 5, game20, [6, 7, 2, 0, 1, 3, 9, 8, 10], proof20⟩,
  ⟨5, 7, game129, [4, 1, 0, 2, 3, 9, 8, 10], proof129⟩,
  ⟨6, 2, game28, [1, 4, 5, 3, 10, 8, 7, 9], proof28⟩,
  ⟨7, 5, game45, [0, 1, 2, 3, 6, 9, 8, 10], proof45⟩,
  ⟨8, 9, game120, [10, 3, 4, 1, 5, 6, 2, 7, 0], proof120⟩,
  ⟨9, 8, game121, [0, 3, 1, 2, 4, 5, 6, 7, 10], proof121⟩,
  ⟨10, 8, game121, [0, 3, 1, 2, 4, 5, 6, 7, 9], proof121⟩] (by decide +kernel)

def game131 : Targets := [[0, 1, 2, 3], [1, 4, 5], [4, 6, 7, 8], [2, 6, 9], [3, 8, 9], [3, 7, 10], [5, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof131 : Guarded game131 := Binary.certify game131 [
  ⟨0, 3, game37, [7, 8, 4, 6, 1, 5, 2, 9, 10], proof37⟩,
  ⟨1, 3, game40, [7, 8, 6, 4, 2, 9, 10, 5], proof40⟩,
  ⟨2, 3, game40, [7, 8, 4, 6, 1, 5, 10, 9], proof40⟩,
  ⟨3, 9, game15, [0, 2, 1, 6, 8, 7, 4, 10, 5], proof15⟩,
  ⟨4, 3, game7, [7, 8, 6, 1, 5, 2, 9, 10], proof7⟩,
  ⟨5, 3, game45, [7, 8, 4, 6, 1, 10, 9, 2], proof45⟩,
  ⟨6, 3, game7, [7, 8, 4, 2, 9, 1, 5, 10], proof7⟩,
  ⟨7, 3, game36, [1, 4, 5, 8, 6, 10, 9, 2], proof36⟩,
  ⟨8, 3, game36, [1, 4, 5, 7, 6, 10, 9, 2], proof36⟩,
  ⟨9, 3, game45, [7, 8, 6, 4, 2, 10, 5, 1], proof45⟩,
  ⟨10, 3, game46, [7, 8, 4, 6, 1, 5, 2, 9], proof46⟩] (by decide +kernel)

def game132 : Targets := [[0, 1, 2, 3], [2, 4, 5], [3, 5, 6], [3, 7], [4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof132 : Guarded game132 := Binary.certify game132 [
  ⟨0, 3, game4, [2, 5, 4, 6, 7], proof4⟩,
  ⟨1, 3, game4, [2, 5, 4, 6, 7], proof4⟩,
  ⟨2, 3, game2, [6, 7, 4, 5], proof2⟩,
  ⟨3, 7, game6, [0, 1, 2, 6, 5, 4], proof6⟩,
  ⟨4, 3, game3, [2, 5, 6, 7], proof3⟩,
  ⟨5, 3, game2, [6, 7, 4, 2], proof2⟩,
  ⟨6, 3, game2, [2, 5, 4, 7], proof2⟩,
  ⟨7, 3, game2, [2, 5, 4, 6], proof2⟩] (by decide +kernel)

def game133 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [2, 7], [3, 6, 7, 9], [5, 8, 9], [6, 10], [3, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof133 : Guarded game133 := Binary.certify game133 [
  ⟨0, 3, game17, [2, 7, 8, 9, 5, 1, 4, 6, 10], proof17⟩,
  ⟨1, 3, game31, [2, 7, 8, 9, 5, 10, 6, 4], proof31⟩,
  ⟨2, 7, game51, [0, 1, 3, 9, 5, 8, 4, 6, 10], proof51⟩,
  ⟨3, 6, game28, [0, 1, 2, 5, 9, 8, 7, 10], proof28⟩,
  ⟨4, 3, game31, [2, 7, 8, 9, 5, 10, 6, 1], proof31⟩,
  ⟨5, 3, game30, [2, 7, 8, 9, 1, 4, 6, 10], proof30⟩,
  ⟨6, 10, game69, [4, 5, 1, 8, 9, 0, 2, 3, 7], proof69⟩,
  ⟨7, 2, game132, [1, 4, 5, 6, 8, 9, 3, 10], proof132⟩,
  ⟨8, 3, game62, [2, 7, 1, 4, 5, 6, 9, 10], proof62⟩,
  ⟨9, 3, game62, [2, 7, 1, 4, 5, 6, 8, 10], proof62⟩,
  ⟨10, 6, game67, [5, 9, 8, 0, 1, 2, 3, 7], proof67⟩] (by decide +kernel)

def game134 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [5, 7, 8], [3, 6, 9], [2, 7, 9], [6, 10], [3, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof134 : Guarded game134 := Binary.certify game134 [
  ⟨0, 3, game15, [2, 9, 7, 1, 4, 6, 5, 10, 8], proof15⟩,
  ⟨1, 3, game7, [2, 9, 7, 10, 6, 8, 5, 4], proof7⟩,
  ⟨2, 3, game45, [1, 4, 6, 5, 10, 9, 7, 8], proof45⟩,
  ⟨3, 6, game7, [0, 1, 2, 10, 8, 9, 7, 5], proof7⟩,
  ⟨4, 3, game7, [2, 9, 7, 10, 6, 8, 5, 1], proof7⟩,
  ⟨5, 3, game28, [1, 4, 6, 2, 9, 7, 10, 8], proof28⟩,
  ⟨6, 10, game69, [4, 5, 1, 8, 7, 0, 3, 2, 9], proof69⟩,
  ⟨7, 3, game62, [2, 9, 1, 4, 5, 6, 8, 10], proof62⟩,
  ⟨8, 3, game67, [2, 9, 7, 1, 4, 6, 5, 10], proof67⟩,
  ⟨9, 3, game45, [1, 4, 6, 5, 10, 2, 7, 8], proof45⟩,
  ⟨10, 6, game40, [0, 1, 2, 3, 9, 7, 5, 8], proof40⟩] (by decide +kernel)

def game135 : Targets := [[0, 1, 2], [3, 4, 5], [1, 4, 7], [2, 5, 8], [6, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof135 : Guarded game135 := Binary.certify game135 [
  ⟨0, 1, game8, [3, 4, 5, 6, 7, 8, 2], proof8⟩,
  ⟨1, 2, game50, [3, 5, 4, 6, 8, 7], proof50⟩,
  ⟨2, 1, game50, [3, 4, 5, 6, 7, 8], proof50⟩,
  ⟨3, 1, game6, [6, 7, 8, 4, 5, 2], proof6⟩,
  ⟨4, 1, game6, [6, 7, 8, 3, 5, 2], proof6⟩,
  ⟨5, 1, game27, [3, 4, 6, 7, 8, 2], proof27⟩,
  ⟨6, 1, game6, [3, 4, 5, 7, 8, 2], proof6⟩,
  ⟨7, 1, game6, [3, 4, 5, 6, 8, 2], proof6⟩,
  ⟨8, 1, game27, [6, 7, 3, 4, 5, 2], proof27⟩] (by decide +kernel)

def game136 : Targets := [[0, 1, 2], [3, 4, 5], [6, 7], [1, 4, 8], [2, 5, 9], [2, 4, 7, 10], [6, 8, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof136 : Guarded game136 := Binary.certify game136 [
  ⟨0, 2, game15, [3, 5, 4, 9, 10, 6, 8, 7, 1], proof15⟩,
  ⟨1, 2, game67, [3, 5, 4, 9, 10, 6, 8, 7], proof67⟩,
  ⟨2, 4, game62, [0, 1, 8, 10, 6, 9, 7, 5], proof62⟩,
  ⟨3, 2, game45, [9, 10, 6, 8, 7, 5, 4, 1], proof45⟩,
  ⟨4, 2, game62, [3, 5, 9, 10, 6, 8, 7, 1], proof62⟩,
  ⟨5, 2, game45, [9, 10, 6, 8, 7, 3, 4, 1], proof45⟩,
  ⟨6, 7, game135, [0, 1, 2, 3, 4, 5, 10, 8, 9], proof135⟩,
  ⟨7, 6, game97, [0, 1, 2, 8, 4, 9, 5, 3, 10], proof97⟩,
  ⟨8, 2, game28, [3, 5, 4, 9, 10, 6, 1, 7], proof28⟩,
  ⟨9, 2, game7, [3, 5, 4, 7, 6, 1, 8, 10], proof7⟩,
  ⟨10, 2, game7, [3, 5, 4, 7, 6, 1, 8, 9], proof7⟩] (by decide +kernel)

def game137 : Targets := [[0, 1, 2, 3], [3, 6], [4, 5, 6], [1, 7, 8], [2, 5, 9], [3, 5, 8, 10], [7, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof137 : Guarded game137 := Binary.certify game137 [
  ⟨0, 3, game13, [1, 8, 7, 4, 6, 5, 10, 9, 2], proof13⟩,
  ⟨1, 3, game7, [4, 6, 5, 8, 7, 2, 9, 10], proof7⟩,
  ⟨2, 3, game34, [1, 8, 7, 4, 6, 5, 10, 9], proof34⟩,
  ⟨3, 6, game76, [0, 1, 2, 7, 8, 9, 5, 10], proof76⟩,
  ⟨4, 3, game7, [1, 8, 7, 6, 5, 10, 9, 2], proof7⟩,
  ⟨5, 3, game31, [4, 6, 1, 8, 7, 2, 9, 10], proof31⟩,
  ⟨6, 3, game7, [1, 8, 7, 4, 5, 10, 9, 2], proof7⟩,
  ⟨7, 3, game31, [1, 8, 4, 6, 5, 10, 9, 2], proof31⟩,
  ⟨8, 3, game7, [4, 6, 5, 1, 7, 2, 9, 10], proof7⟩,
  ⟨9, 3, game28, [1, 8, 7, 4, 6, 5, 10, 2], proof28⟩,
  ⟨10, 3, game34, [4, 6, 5, 1, 8, 7, 2, 9], proof34⟩] (by decide +kernel)

def game138 : Targets := [[0, 1, 2], [1, 3, 4], [2, 5, 6], [4, 5, 7], [1, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof138 : Guarded game138 := Binary.certify game138 [
  ⟨0, 1, game4, [2, 6, 5, 4, 7], proof4⟩,
  ⟨1, 5, game29, [0, 2, 3, 4, 6, 7], proof29⟩,
  ⟨2, 1, game2, [4, 7, 5, 6], proof2⟩,
  ⟨3, 1, game4, [2, 6, 5, 4, 7], proof4⟩,
  ⟨4, 1, game2, [2, 6, 5, 7], proof2⟩,
  ⟨5, 1, game3, [2, 6, 4, 7], proof3⟩,
  ⟨6, 1, game2, [4, 7, 5, 2], proof2⟩,
  ⟨7, 1, game2, [2, 6, 5, 4], proof2⟩] (by decide +kernel)

def game139 : Targets := [[0, 1, 2, 3], [4, 5, 6], [1, 7], [2, 5, 8], [3, 6, 9], [3, 5, 7, 10], [8, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof139 : Guarded game139 := Binary.certify game139 [
  ⟨0, 3, game10, [1, 7, 4, 6, 5, 9, 10, 8, 2], proof10⟩,
  ⟨1, 7, game135, [0, 2, 3, 4, 5, 6, 10, 8, 9], proof135⟩,
  ⟨2, 3, game53, [1, 7, 4, 6, 5, 9, 10, 8], proof53⟩,
  ⟨3, 5, game28, [0, 2, 1, 8, 10, 9, 7, 6], proof28⟩,
  ⟨4, 3, game31, [1, 7, 9, 10, 8, 6, 5, 2], proof31⟩,
  ⟨5, 3, game30, [1, 7, 4, 6, 9, 10, 8, 2], proof30⟩,
  ⟨6, 3, game31, [1, 7, 9, 10, 8, 4, 5, 2], proof31⟩,
  ⟨7, 1, game138, [2, 5, 8, 4, 6, 9, 10, 3], proof138⟩,
  ⟨8, 3, game30, [1, 7, 9, 10, 4, 6, 5, 2], proof30⟩,
  ⟨9, 3, game31, [1, 7, 4, 6, 5, 10, 8, 2], proof31⟩,
  ⟨10, 3, game31, [1, 7, 4, 6, 5, 9, 8, 2], proof31⟩] (by decide +kernel)

def game140 : Targets := [[0, 1, 2], [1, 3, 4, 5], [4, 7], [5, 8], [2, 6, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof140 : Guarded game140 := Binary.certify game140 [
  ⟨0, 1, game23, [2, 6, 7, 8, 4, 5], proof23⟩,
  ⟨1, 4, game23, [6, 7, 2, 8, 0, 5], proof23⟩,
  ⟨2, 4, game27, [0, 1, 6, 7, 8, 5], proof27⟩,
  ⟨3, 1, game23, [2, 6, 7, 8, 4, 5], proof23⟩,
  ⟨4, 7, game6, [0, 2, 1, 8, 5, 3], proof6⟩,
  ⟨5, 8, game6, [0, 2, 1, 7, 4, 3], proof6⟩,
  ⟨6, 2, game23, [1, 3, 4, 5, 7, 8], proof23⟩,
  ⟨7, 4, game6, [0, 1, 2, 5, 8, 6], proof6⟩,
  ⟨8, 5, game6, [0, 1, 2, 4, 7, 6], proof6⟩] (by decide +kernel)

def game141 : Targets := [[0, 1, 2, 3], [2, 6], [3, 7], [4, 5, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof141 : Guarded game141 := Binary.certify game141 [
  ⟨0, 2, game14, [4, 5, 6, 7, 3], proof14⟩,
  ⟨1, 2, game14, [4, 5, 6, 7, 3], proof14⟩,
  ⟨2, 6, game2, [0, 1, 3, 7], proof2⟩,
  ⟨3, 7, game2, [0, 1, 2, 6], proof2⟩,
  ⟨4, 2, game2, [5, 6, 7, 3], proof2⟩,
  ⟨5, 2, game2, [4, 6, 7, 3], proof2⟩,
  ⟨6, 2, game2, [4, 5, 7, 3], proof2⟩,
  ⟨7, 3, game2, [4, 5, 6, 2], proof2⟩] (by decide +kernel)

def game142 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [2, 7], [3, 6, 9], [5, 7, 8, 9], [6, 10], [3, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof142 : Guarded game142 := Binary.certify game142 [
  ⟨0, 3, game113, [1, 4, 5, 6, 8, 9, 7, 10, 2], proof113⟩,
  ⟨1, 3, game45, [8, 9, 7, 5, 2, 10, 6, 4], proof45⟩,
  ⟨2, 7, game70, [4, 5, 1, 6, 0, 3, 8, 10, 9], proof70⟩,
  ⟨3, 6, game67, [0, 1, 2, 5, 9, 8, 7, 10], proof67⟩,
  ⟨4, 3, game45, [8, 9, 7, 5, 2, 10, 6, 1], proof45⟩,
  ⟨5, 3, game28, [1, 4, 6, 8, 9, 7, 10, 2], proof28⟩,
  ⟨6, 10, game140, [4, 1, 5, 0, 2, 3, 8, 7, 9], proof140⟩,
  ⟨7, 2, game132, [1, 4, 5, 6, 8, 9, 3, 10], proof132⟩,
  ⟨8, 3, game45, [1, 4, 6, 5, 10, 2, 7, 9], proof45⟩,
  ⟨9, 3, game45, [1, 4, 6, 5, 10, 2, 7, 8], proof45⟩,
  ⟨10, 6, game141, [0, 1, 2, 3, 5, 9, 7, 8], proof141⟩] (by decide +kernel)

def game143 : Targets := [[0, 1, 2, 3], [3, 7], [4, 5, 6, 7], [2, 6, 8]]
set_option maxHeartbeats 5000000 in
theorem proof143 : Guarded game143 := Binary.certify game143 [
  ⟨0, 2, game14, [4, 5, 6, 7, 3], proof14⟩,
  ⟨1, 2, game14, [4, 5, 6, 7, 3], proof14⟩,
  ⟨2, 3, game14, [4, 5, 7, 6, 8], proof14⟩,
  ⟨3, 7, game4, [0, 1, 2, 6, 8], proof4⟩,
  ⟨4, 2, game2, [5, 6, 7, 3], proof2⟩,
  ⟨5, 2, game2, [4, 6, 7, 3], proof2⟩,
  ⟨6, 2, game2, [4, 5, 7, 3], proof2⟩,
  ⟨7, 3, game4, [2, 8, 6, 4, 5], proof4⟩,
  ⟨8, 2, game14, [4, 5, 6, 7, 3], proof14⟩] (by decide +kernel)

def game144 : Targets := [[0, 1, 2, 3], [3, 6], [2, 7], [4, 5, 6, 7], [2, 5, 8]]
set_option maxHeartbeats 5000000 in
theorem proof144 : Guarded game144 := Binary.certify game144 [
  ⟨0, 2, game14, [4, 5, 7, 6, 3], proof14⟩,
  ⟨1, 2, game14, [4, 5, 7, 6, 3], proof14⟩,
  ⟨2, 7, game27, [5, 8, 0, 1, 3, 6], proof27⟩,
  ⟨3, 6, game74, [0, 1, 2, 5, 8, 7], proof74⟩,
  ⟨4, 2, game2, [5, 7, 6, 3], proof2⟩,
  ⟨5, 2, game2, [4, 7, 6, 3], proof2⟩,
  ⟨6, 3, game22, [4, 5, 7, 8, 2], proof22⟩,
  ⟨7, 2, game2, [4, 5, 6, 3], proof2⟩,
  ⟨8, 2, game14, [4, 5, 7, 6, 3], proof14⟩] (by decide +kernel)

def game145 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [3, 9], [4, 7, 8, 9], [6, 10], [2, 7, 10], [3, 5, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof145 : Guarded game145 := Binary.certify game145 [
  ⟨0, 3, game64, [8, 9, 4, 7, 1, 5, 6, 2, 10], proof64⟩,
  ⟨1, 3, game46, [8, 9, 4, 7, 5, 6, 2, 10], proof46⟩,
  ⟨2, 10, game64, [5, 6, 4, 1, 7, 8, 9, 0, 3], proof64⟩,
  ⟨3, 9, game66, [0, 1, 2, 4, 5, 6, 7, 10, 8], proof66⟩,
  ⟨4, 3, game34, [8, 9, 7, 1, 5, 6, 2, 10], proof34⟩,
  ⟨5, 3, game46, [8, 9, 4, 7, 1, 6, 2, 10], proof46⟩,
  ⟨6, 10, game143, [0, 2, 1, 3, 7, 8, 4, 9, 5], proof143⟩,
  ⟨7, 10, game64, [5, 6, 1, 4, 0, 2, 3, 8, 9], proof64⟩,
  ⟨8, 3, game40, [1, 5, 4, 6, 9, 7, 2, 10], proof40⟩,
  ⟨9, 3, game40, [1, 5, 4, 6, 8, 7, 2, 10], proof40⟩,
  ⟨10, 6, game144, [0, 1, 3, 2, 4, 8, 7, 9, 5], proof144⟩] (by decide +kernel)

def game146 : Targets := [[0, 1, 2, 3], [4, 5, 6], [1, 7], [2, 5, 8], [3, 6, 9], [3, 5, 10], [7, 8, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof146 : Guarded game146 := Binary.certify game146 [
  ⟨0, 3, game15, [4, 6, 5, 9, 10, 7, 8, 1, 2], proof15⟩,
  ⟨1, 7, game97, [0, 2, 3, 8, 5, 9, 6, 4, 10], proof97⟩,
  ⟨2, 3, game67, [4, 6, 5, 9, 10, 7, 8, 1], proof67⟩,
  ⟨3, 5, game67, [0, 2, 1, 8, 10, 9, 7, 6], proof67⟩,
  ⟨4, 3, game45, [9, 10, 7, 8, 1, 6, 5, 2], proof45⟩,
  ⟨5, 3, game62, [4, 6, 9, 10, 7, 8, 1, 2], proof62⟩,
  ⟨6, 3, game45, [9, 10, 7, 8, 1, 4, 5, 2], proof45⟩,
  ⟨7, 1, game138, [2, 5, 8, 4, 6, 9, 10, 3], proof138⟩,
  ⟨8, 3, game28, [4, 6, 5, 9, 10, 7, 2, 1], proof28⟩,
  ⟨9, 3, game7, [4, 6, 5, 1, 7, 2, 8, 10], proof7⟩,
  ⟨10, 3, game7, [4, 6, 5, 1, 7, 2, 8, 9], proof7⟩] (by decide +kernel)

def game147 : Targets := [[0, 1, 2, 3], [0, 4, 5, 6], [1, 7, 8, 9], [4, 7, 10], [3, 5, 9, 10], [5, 8, 11], [2, 10, 11], [3, 12], [6, 9, 12], [1, 4, 11, 12]]
set_option maxHeartbeats 5000000 in
theorem proof147 : Guarded game147 := Binary.certify game147 [
  ⟨0, 3, game128, [2, 10, 11, 9, 6, 12, 7, 8, 1, 4, 5], proof128⟩,
  ⟨1, 3, game123, [0, 6, 5, 4, 2, 11, 10, 9, 12, 8, 7], proof123⟩,
  ⟨2, 1, game130, [0, 4, 5, 6, 7, 10, 8, 11, 12, 3, 9], proof130⟩,
  ⟨3, 12, game131, [6, 0, 4, 5, 1, 2, 7, 8, 9, 10, 11], proof131⟩,
  ⟨4, 11, game133, [8, 1, 7, 9, 2, 0, 3, 10, 6, 5, 12], proof133⟩,
  ⟨5, 11, game134, [8, 1, 7, 9, 2, 0, 3, 4, 6, 10, 12], proof134⟩,
  ⟨6, 3, game136, [0, 5, 4, 2, 11, 10, 9, 12, 8, 7, 1], proof136⟩,
  ⟨7, 3, game137, [0, 6, 5, 4, 2, 11, 10, 9, 12, 8, 1], proof137⟩,
  ⟨8, 1, game109, [0, 4, 6, 5, 7, 10, 2, 11, 12, 3, 9], proof109⟩,
  ⟨9, 3, game139, [0, 6, 5, 4, 2, 11, 10, 12, 8, 7, 1], proof139⟩,
  ⟨10, 11, game142, [8, 1, 7, 9, 2, 0, 3, 4, 6, 5, 12], proof142⟩,
  ⟨11, 12, game145, [6, 0, 4, 5, 1, 3, 2, 7, 9, 8, 10], proof145⟩,
  ⟨12, 3, game146, [0, 6, 5, 4, 2, 11, 10, 9, 8, 7, 1], proof146⟩] (by decide +kernel)

def game148 : Targets := [[0, 1, 2], [3, 4, 5]]
set_option maxHeartbeats 5000000 in
theorem proof148 : Guarded game148 := Binary.certify game148 [
  ⟨0, 1, game5, [3, 4, 5], proof5⟩,
  ⟨1, 0, game5, [3, 4, 5], proof5⟩,
  ⟨2, 0, game5, [3, 4, 5], proof5⟩,
  ⟨3, 0, game1, [4, 5], proof1⟩,
  ⟨4, 0, game1, [3, 5], proof1⟩,
  ⟨5, 0, game1, [3, 4], proof1⟩] (by decide +kernel)

def game149 : Targets := [[0, 1, 2], [3, 4, 5], [5, 7], [1, 4, 6, 7], [2, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof149 : Guarded game149 := Binary.certify game149 [
  ⟨0, 7, game9, [1, 2, 3, 4, 5], proof9⟩,
  ⟨1, 7, game9, [0, 2, 3, 4, 5], proof9⟩,
  ⟨2, 7, game9, [0, 1, 3, 4, 5], proof9⟩,
  ⟨3, 7, game9, [4, 5, 0, 1, 2], proof9⟩,
  ⟨4, 7, game9, [3, 5, 0, 1, 2], proof9⟩,
  ⟨5, 7, game9, [3, 4, 0, 1, 2], proof9⟩,
  ⟨6, 7, game148, [0, 1, 2, 3, 4, 5], proof148⟩,
  ⟨7, 5, game6, [4, 6, 1, 8, 2, 0], proof6⟩,
  ⟨8, 7, game148, [0, 1, 2, 3, 4, 5], proof148⟩] (by decide +kernel)

def game150 : Targets := [[0, 1, 2], [1, 3, 4, 5], [2, 4, 6], [5, 8], [4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof150 : Guarded game150 := Binary.certify game150 [
  ⟨0, 4, game3, [1, 2, 5, 8], proof3⟩,
  ⟨1, 4, game3, [0, 2, 5, 8], proof3⟩,
  ⟨2, 4, game3, [0, 1, 5, 8], proof3⟩,
  ⟨3, 4, game9, [5, 8, 0, 1, 2], proof9⟩,
  ⟨4, 5, game27, [7, 8, 0, 1, 2, 6], proof27⟩,
  ⟨5, 8, game21, [0, 1, 2, 3, 4, 6], proof21⟩,
  ⟨6, 4, game9, [5, 8, 0, 1, 2], proof9⟩,
  ⟨7, 4, game9, [5, 8, 0, 1, 2], proof9⟩,
  ⟨8, 5, game6, [0, 1, 2, 7, 4, 6], proof6⟩] (by decide +kernel)

def game151 : Targets := [[0, 1, 2], [3, 4, 5], [2, 5, 7], [1, 6, 7], [4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof151 : Guarded game151 := Binary.certify game151 [
  ⟨0, 7, game9, [1, 2, 3, 4, 5], proof9⟩,
  ⟨1, 7, game9, [0, 2, 3, 4, 5], proof9⟩,
  ⟨2, 7, game9, [0, 1, 3, 4, 5], proof9⟩,
  ⟨3, 7, game9, [4, 5, 0, 1, 2], proof9⟩,
  ⟨4, 7, game9, [3, 5, 0, 1, 2], proof9⟩,
  ⟨5, 7, game9, [3, 4, 0, 1, 2], proof9⟩,
  ⟨6, 7, game148, [0, 1, 2, 3, 4, 5], proof148⟩,
  ⟨7, 2, game27, [1, 6, 3, 5, 4, 8], proof27⟩,
  ⟨8, 7, game148, [0, 1, 2, 3, 4, 5], proof148⟩] (by decide +kernel)

def game152 : Targets := [[0, 1, 2], [1, 3, 4, 5], [2, 5, 7], [4, 6, 7], [4, 8]]
set_option maxHeartbeats 5000000 in
theorem proof152 : Guarded game152 := Binary.certify game152 [
  ⟨0, 4, game2, [5, 7, 2, 1], proof2⟩,
  ⟨1, 4, game2, [5, 7, 2, 0], proof2⟩,
  ⟨2, 4, game3, [0, 1, 5, 7], proof3⟩,
  ⟨3, 4, game4, [0, 1, 2, 5, 7], proof4⟩,
  ⟨4, 8, game32, [6, 7, 0, 1, 2, 3, 5], proof32⟩,
  ⟨5, 4, game2, [0, 1, 2, 7], proof2⟩,
  ⟨6, 4, game4, [0, 1, 2, 5, 7], proof4⟩,
  ⟨7, 4, game2, [0, 1, 2, 5], proof2⟩,
  ⟨8, 4, game4, [0, 1, 2, 5, 7], proof4⟩] (by decide +kernel)

def game153 : Targets := [[0, 1, 2, 3], [2, 4, 5], [3, 6, 7], [3, 5, 8], [7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof153 : Guarded game153 := Binary.certify game153 [
  ⟨0, 3, game9, [7, 8, 2, 4, 5], proof9⟩,
  ⟨1, 3, game9, [7, 8, 2, 4, 5], proof9⟩,
  ⟨2, 3, game3, [4, 5, 7, 8], proof3⟩,
  ⟨3, 7, game6, [0, 1, 2, 8, 5, 4], proof6⟩,
  ⟨4, 3, game3, [2, 5, 7, 8], proof3⟩,
  ⟨5, 3, game3, [2, 4, 7, 8], proof3⟩,
  ⟨6, 3, game9, [7, 8, 2, 4, 5], proof9⟩,
  ⟨7, 8, game16, [4, 5, 2, 0, 1, 3, 6], proof16⟩,
  ⟨8, 7, game24, [0, 1, 2, 3, 4, 5], proof24⟩] (by decide +kernel)

def game154 : Targets := [[0, 1, 2, 3], [4, 5, 6], [2, 5, 7], [3, 8], [2, 6, 8]]
set_option maxHeartbeats 5000000 in
theorem proof154 : Guarded game154 := Binary.certify game154 [
  ⟨0, 2, game9, [3, 8, 4, 5, 6], proof9⟩,
  ⟨1, 2, game9, [3, 8, 4, 5, 6], proof9⟩,
  ⟨2, 6, game27, [5, 7, 0, 1, 3, 8], proof27⟩,
  ⟨3, 8, game8, [0, 1, 2, 4, 6, 5, 7], proof8⟩,
  ⟨4, 2, game3, [3, 8, 5, 6], proof3⟩,
  ⟨5, 2, game3, [3, 8, 4, 6], proof3⟩,
  ⟨6, 2, game3, [3, 8, 4, 5], proof3⟩,
  ⟨7, 2, game9, [3, 8, 4, 5, 6], proof9⟩,
  ⟨8, 3, game22, [4, 5, 6, 7, 2], proof22⟩] (by decide +kernel)

def game155 : Targets := [[0, 1], [2, 3], [4, 5, 6], [3, 6, 8], [1, 5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof155 : Guarded game155 := Binary.certify game155 [
  ⟨0, 1, game6, [4, 5, 6, 2, 3, 8], proof6⟩,
  ⟨1, 0, game32, [2, 3, 4, 5, 6, 7, 8], proof32⟩,
  ⟨2, 3, game16, [4, 6, 5, 7, 8, 1, 0], proof16⟩,
  ⟨3, 2, game55, [0, 1, 4, 5, 6, 7, 8], proof55⟩,
  ⟨4, 3, game23, [7, 8, 1, 5, 0, 6], proof23⟩,
  ⟨5, 3, game27, [4, 6, 7, 8, 1, 0], proof27⟩,
  ⟨6, 3, game23, [7, 8, 1, 5, 0, 4], proof23⟩,
  ⟨7, 1, game6, [4, 5, 6, 2, 3, 8], proof6⟩,
  ⟨8, 3, game6, [4, 6, 5, 0, 1, 7], proof6⟩] (by decide +kernel)

def game156 : Targets := [[0, 1, 2, 3], [0, 4, 5], [1, 6, 7], [2, 5, 6, 8], [3, 7, 9], [4, 8, 9], [5, 7, 10], [3, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof156 : Guarded game156 := Binary.certify game156 [
  ⟨0, 3, game149, [1, 6, 7, 9, 8, 4, 2, 5, 10], proof149⟩,
  ⟨1, 3, game150, [9, 8, 4, 2, 5, 6, 0, 10, 7], proof150⟩,
  ⟨2, 3, game151, [1, 7, 6, 9, 4, 8, 10, 5, 0], proof151⟩,
  ⟨3, 7, game152, [1, 2, 0, 6, 8, 5, 9, 4, 10], proof152⟩,
  ⟨4, 5, game153, [0, 2, 1, 3, 6, 7, 10, 8, 9], proof153⟩,
  ⟨5, 7, game114, [1, 2, 3, 0, 6, 8, 10, 9, 4], proof114⟩,
  ⟨6, 5, game154, [0, 2, 3, 1, 4, 8, 9, 10, 7], proof154⟩,
  ⟨7, 5, game61, [0, 2, 1, 3, 6, 4, 8, 9, 10], proof61⟩,
  ⟨8, 7, game155, [10, 3, 9, 4, 6, 2, 5, 1, 0], proof155⟩,
  ⟨9, 3, game150, [1, 6, 7, 2, 5, 8, 10, 0, 4], proof150⟩,
  ⟨10, 3, game149, [9, 8, 4, 1, 6, 7, 2, 5, 0], proof149⟩] (by decide +kernel)

def game157 : Targets := [[0, 1, 2, 3], [2, 4, 5], [3, 5, 6], [3, 7]]
set_option maxHeartbeats 5000000 in
theorem proof157 : Guarded game157 := Binary.certify game157 [
  ⟨0, 3, game5, [2, 4, 5], proof5⟩,
  ⟨1, 3, game5, [2, 4, 5], proof5⟩,
  ⟨2, 3, game1, [4, 5], proof1⟩,
  ⟨3, 7, game6, [0, 1, 2, 6, 5, 4], proof6⟩,
  ⟨4, 3, game1, [2, 5], proof1⟩,
  ⟨5, 3, game1, [2, 4], proof1⟩,
  ⟨6, 3, game5, [2, 4, 5], proof5⟩,
  ⟨7, 3, game5, [2, 4, 5], proof5⟩] (by decide +kernel)

def game158 : Targets := [[0, 1, 2], [3, 4, 5], [2, 4, 6], [2, 5, 7]]
set_option maxHeartbeats 5000000 in
theorem proof158 : Guarded game158 := Binary.certify game158 [
  ⟨0, 2, game5, [3, 4, 5], proof5⟩,
  ⟨1, 2, game5, [3, 4, 5], proof5⟩,
  ⟨2, 4, game3, [0, 1, 5, 7], proof3⟩,
  ⟨3, 2, game1, [4, 5], proof1⟩,
  ⟨4, 2, game1, [3, 5], proof1⟩,
  ⟨5, 2, game1, [3, 4], proof1⟩,
  ⟨6, 2, game5, [3, 4, 5], proof5⟩,
  ⟨7, 2, game5, [3, 4, 5], proof5⟩] (by decide +kernel)

def game159 : Targets := [[0, 1, 2], [2, 3, 4], [5, 6], [2, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof159 : Guarded game159 := Binary.certify game159 [
  ⟨0, 2, game1, [5, 6], proof1⟩,
  ⟨1, 2, game1, [5, 6], proof1⟩,
  ⟨2, 6, game3, [0, 1, 3, 4], proof3⟩,
  ⟨3, 2, game1, [5, 6], proof1⟩,
  ⟨4, 2, game1, [5, 6], proof1⟩,
  ⟨5, 6, game4, [0, 1, 2, 3, 4], proof4⟩,
  ⟨6, 5, game74, [0, 1, 2, 3, 4, 7], proof74⟩,
  ⟨7, 2, game1, [5, 6], proof1⟩] (by decide +kernel)

end Cube5.Pattern

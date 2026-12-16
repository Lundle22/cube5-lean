import Cube5.TemplatePart1

namespace Cube5.Pattern

def game64 : Targets := [[0, 1, 2, 3], [2, 4, 5, 6], [6, 8], [3, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof64 : Guarded game64 := Binary.certify game64 [
  ⟨0, 2, game2, [3, 7, 8, 6], proof2⟩,
  ⟨1, 2, game2, [3, 7, 8, 6], proof2⟩,
  ⟨2, 3, game2, [4, 5, 6, 8], proof2⟩,
  ⟨3, 6, game9, [7, 8, 0, 1, 2], proof9⟩,
  ⟨4, 2, game2, [3, 7, 8, 6], proof2⟩,
  ⟨5, 2, game2, [3, 7, 8, 6], proof2⟩,
  ⟨6, 8, game18, [0, 1, 3, 2, 4, 5], proof18⟩,
  ⟨7, 3, game14, [2, 4, 5, 6, 8], proof14⟩,
  ⟨8, 6, game14, [0, 1, 2, 3, 7], proof14⟩] (by decide +kernel)

def game65 : Targets := [[0, 1, 2, 3], [4, 5, 6], [1, 4, 7, 8], [2, 5, 9], [3, 10], [2, 6, 8, 10], [7, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof65 : Guarded game65 := Binary.certify game65 [
  ⟨0, 2, game20, [5, 6, 4, 1, 8, 7, 3, 10, 9], proof20⟩,
  ⟨1, 2, game7, [5, 6, 4, 3, 10, 8, 7, 9], proof7⟩,
  ⟨2, 10, game20, [0, 3, 1, 7, 8, 4, 9, 5, 6], proof20⟩,
  ⟨3, 10, game37, [7, 8, 1, 4, 0, 2, 6, 5, 9], proof37⟩,
  ⟨4, 2, game31, [5, 6, 1, 8, 7, 3, 10, 9], proof31⟩,
  ⟨5, 2, game45, [1, 8, 4, 7, 6, 3, 10, 9], proof45⟩,
  ⟨6, 2, game45, [1, 8, 4, 7, 5, 3, 10, 9], proof45⟩,
  ⟨7, 10, game37, [0, 3, 1, 2, 8, 4, 9, 5, 6], proof37⟩,
  ⟨8, 2, game7, [5, 6, 4, 3, 10, 1, 7, 9], proof7⟩,
  ⟨9, 10, game64, [7, 8, 1, 4, 0, 3, 2, 6, 5], proof64⟩,
  ⟨10, 3, game25, [1, 7, 4, 8, 9, 6, 5, 2], proof25⟩] (by decide +kernel)

def game66 : Targets := [[0, 1, 2], [1, 3, 4, 5], [5, 7], [2, 6, 7], [4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof66 : Guarded game66 := Binary.certify game66 [
  ⟨0, 7, game14, [3, 4, 5, 1, 2], proof14⟩,
  ⟨1, 7, game9, [0, 2, 3, 4, 5], proof9⟩,
  ⟨2, 7, game14, [3, 4, 5, 1, 0], proof14⟩,
  ⟨3, 7, game4, [0, 2, 1, 4, 5], proof4⟩,
  ⟨4, 7, game4, [0, 2, 1, 3, 5], proof4⟩,
  ⟨5, 7, game4, [0, 2, 1, 3, 4], proof4⟩,
  ⟨6, 7, game18, [3, 4, 5, 1, 0, 2], proof18⟩,
  ⟨7, 5, game27, [4, 8, 0, 1, 2, 6], proof27⟩,
  ⟨8, 7, game18, [3, 4, 5, 1, 0, 2], proof18⟩] (by decide +kernel)

def game67 : Targets := [[0, 1, 2], [2, 6], [3, 4, 5, 6], [5, 7]]
set_option maxHeartbeats 5000000 in
theorem proof67 : Guarded game67 := Binary.certify game67 [
  ⟨0, 2, game14, [3, 4, 6, 5, 7], proof14⟩,
  ⟨1, 2, game14, [3, 4, 6, 5, 7], proof14⟩,
  ⟨2, 6, game3, [0, 1, 5, 7], proof3⟩,
  ⟨3, 2, game2, [4, 6, 5, 7], proof2⟩,
  ⟨4, 2, game2, [3, 6, 5, 7], proof2⟩,
  ⟨5, 7, game50, [0, 1, 2, 3, 4, 6], proof50⟩,
  ⟨6, 2, game2, [3, 4, 5, 7], proof2⟩,
  ⟨7, 5, game2, [0, 1, 2, 6], proof2⟩] (by decide +kernel)

def game68 : Targets := [[0, 1, 2, 3], [1, 4, 5], [3, 8], [6, 7, 8], [3, 5, 7, 9], [5, 10], [2, 6, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof68 : Guarded game68 := Binary.certify game68 [
  ⟨0, 3, game19, [7, 8, 6, 1, 4, 5, 2, 9, 10], proof19⟩,
  ⟨1, 5, game46, [9, 10, 2, 6, 0, 3, 7, 8], proof46⟩,
  ⟨2, 3, game34, [7, 8, 6, 1, 4, 5, 9, 10], proof34⟩,
  ⟨3, 8, game66, [0, 2, 1, 6, 9, 10, 4, 5, 7], proof66⟩,
  ⟨4, 5, game64, [9, 10, 2, 6, 0, 1, 3, 7, 8], proof64⟩,
  ⟨5, 10, game61, [0, 2, 1, 3, 4, 6, 7, 8, 9], proof61⟩,
  ⟨6, 3, game53, [7, 8, 1, 4, 5, 2, 9, 10], proof53⟩,
  ⟨7, 3, game67, [1, 4, 5, 2, 9, 6, 10, 8], proof67⟩,
  ⟨8, 3, game67, [1, 4, 5, 2, 9, 6, 10, 7], proof67⟩,
  ⟨9, 3, game34, [7, 8, 6, 1, 4, 5, 2, 10], proof34⟩,
  ⟨10, 5, game40, [0, 1, 2, 3, 9, 6, 7, 8], proof40⟩] (by decide +kernel)

def game69 : Targets := [[0, 1, 2], [1, 3, 4], [2, 5, 6, 7], [6, 8], [4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof69 : Guarded game69 := Binary.certify game69 [
  ⟨0, 1, game24, [2, 5, 7, 6, 4, 8], proof24⟩,
  ⟨1, 4, game23, [5, 7, 2, 6, 0, 8], proof23⟩,
  ⟨2, 1, game22, [4, 7, 8, 5, 6], proof22⟩,
  ⟨3, 1, game24, [2, 5, 7, 6, 4, 8], proof24⟩,
  ⟨4, 6, game27, [7, 8, 0, 2, 1, 3], proof27⟩,
  ⟨5, 1, game22, [2, 7, 6, 4, 8], proof22⟩,
  ⟨6, 8, game8, [3, 4, 1, 5, 7, 2, 0], proof8⟩,
  ⟨7, 4, game6, [0, 1, 2, 8, 6, 5], proof6⟩,
  ⟨8, 6, game6, [0, 2, 1, 7, 4, 3], proof6⟩] (by decide +kernel)

def game70 : Targets := [[0, 1, 2, 3], [2, 4, 5], [3, 7], [5, 6, 7], [3, 5, 8]]
set_option maxHeartbeats 5000000 in
theorem proof70 : Guarded game70 := Binary.certify game70 [
  ⟨0, 3, game4, [2, 4, 5, 6, 7], proof4⟩,
  ⟨1, 3, game4, [2, 4, 5, 6, 7], proof4⟩,
  ⟨2, 3, game2, [6, 7, 5, 4], proof2⟩,
  ⟨3, 7, game6, [0, 1, 2, 8, 5, 4], proof6⟩,
  ⟨4, 3, game2, [6, 7, 5, 2], proof2⟩,
  ⟨5, 3, game3, [2, 4, 6, 7], proof3⟩,
  ⟨6, 3, game2, [2, 4, 5, 7], proof2⟩,
  ⟨7, 3, game2, [2, 4, 5, 6], proof2⟩,
  ⟨8, 3, game4, [2, 4, 5, 6, 7], proof4⟩] (by decide +kernel)

def game71 : Targets := [[0, 1, 2, 3], [1, 4, 5], [6, 7], [3, 5, 7, 9], [2, 6, 8, 9], [3, 10], [5, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof71 : Guarded game71 := Binary.certify game71 [
  ⟨0, 3, game15, [1, 4, 5, 2, 9, 6, 8, 7, 10], proof15⟩,
  ⟨1, 3, game45, [2, 9, 6, 8, 7, 4, 5, 10], proof45⟩,
  ⟨2, 3, game7, [1, 4, 5, 7, 6, 10, 8, 9], proof7⟩,
  ⟨3, 10, game69, [0, 1, 2, 4, 5, 8, 6, 9, 7], proof69⟩,
  ⟨4, 3, game45, [2, 9, 6, 8, 7, 1, 5, 10], proof45⟩,
  ⟨5, 3, game62, [1, 4, 2, 9, 6, 8, 7, 10], proof62⟩,
  ⟨6, 7, game51, [4, 1, 5, 9, 2, 8, 0, 3, 10], proof51⟩,
  ⟨7, 6, game70, [0, 2, 1, 3, 4, 5, 8, 10, 9], proof70⟩,
  ⟨8, 3, game28, [1, 4, 5, 2, 9, 6, 10, 7], proof28⟩,
  ⟨9, 3, game7, [1, 4, 5, 7, 6, 10, 8, 2], proof7⟩,
  ⟨10, 3, game67, [1, 4, 5, 2, 9, 6, 8, 7], proof67⟩] (by decide +kernel)

def game72 : Targets := [[0, 1, 2, 3], [1, 4, 5], [6, 7], [3, 5, 9], [2, 6, 8, 9], [3, 7, 10], [5, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof72 : Guarded game72 := Binary.certify game72 [
  ⟨0, 3, game15, [1, 4, 5, 2, 9, 6, 8, 7, 10], proof15⟩,
  ⟨1, 3, game45, [2, 9, 6, 8, 7, 4, 5, 10], proof45⟩,
  ⟨2, 3, game7, [1, 4, 5, 7, 6, 10, 8, 9], proof7⟩,
  ⟨3, 7, game66, [0, 2, 1, 6, 8, 9, 4, 5, 10], proof66⟩,
  ⟨4, 3, game45, [2, 9, 6, 8, 7, 1, 5, 10], proof45⟩,
  ⟨5, 3, game62, [1, 4, 2, 9, 6, 8, 7, 10], proof62⟩,
  ⟨6, 7, game52, [0, 1, 2, 3, 4, 5, 10, 8, 9], proof52⟩,
  ⟨7, 6, game70, [0, 2, 1, 3, 4, 5, 8, 10, 9], proof70⟩,
  ⟨8, 3, game28, [1, 4, 5, 2, 9, 6, 10, 7], proof28⟩,
  ⟨9, 3, game7, [1, 4, 5, 7, 6, 10, 8, 2], proof7⟩,
  ⟨10, 3, game67, [1, 4, 5, 2, 9, 6, 8, 7], proof67⟩] (by decide +kernel)

def game73 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [2, 7, 8], [4, 7, 9], [3, 9, 10], [5, 8, 11], [2, 6, 9, 11], [3, 5, 7, 12], [6, 10, 12], [11, 12]]
set_option maxHeartbeats 5000000 in
theorem proof73 : Guarded game73 := Binary.certify game73 [
  ⟨0, 2, game26, [1, 5, 4, 6, 8, 11, 9, 7, 10, 3, 12], proof26⟩,
  ⟨1, 7, game35, [0, 3, 2, 4, 5, 6, 8, 11, 10, 9, 12], proof35⟩,
  ⟨2, 7, game41, [0, 1, 3, 4, 5, 6, 8, 11, 10, 9, 12], proof41⟩,
  ⟨3, 9, game41, [0, 1, 2, 4, 6, 5, 10, 12, 8, 7, 11], proof41⟩,
  ⟨4, 7, game47, [0, 3, 1, 2, 8, 5, 11, 10, 9, 6, 12], proof47⟩,
  ⟨5, 11, game48, [0, 2, 1, 3, 8, 7, 6, 4, 10, 12, 9], proof48⟩,
  ⟨6, 11, game54, [0, 2, 1, 3, 8, 7, 10, 12, 4, 5, 9], proof54⟩,
  ⟨7, 11, game63, [8, 2, 0, 1, 3, 4, 9, 6, 10, 12, 5], proof63⟩,
  ⟨8, 11, game65, [0, 1, 3, 2, 6, 10, 12, 4, 5, 9, 7], proof65⟩,
  ⟨9, 11, game68, [0, 2, 1, 3, 8, 7, 6, 12, 10, 5, 4], proof68⟩,
  ⟨10, 11, game71, [0, 2, 1, 3, 8, 7, 6, 12, 4, 5, 9], proof71⟩,
  ⟨11, 12, game72, [0, 3, 1, 2, 10, 9, 5, 8, 4, 6, 7], proof72⟩,
  ⟨12, 11, game72, [0, 2, 1, 3, 8, 7, 6, 10, 4, 5, 9], proof72⟩] (by decide +kernel)

def game74 : Targets := [[0, 1, 2], [2, 3, 4], [2, 5]]
set_option maxHeartbeats 5000000 in
theorem proof74 : Guarded game74 := Binary.certify game74 [
  ⟨0, 2, game0, [], proof0⟩,
  ⟨1, 2, game0, [], proof0⟩,
  ⟨2, 5, game3, [0, 1, 3, 4], proof3⟩,
  ⟨3, 2, game0, [], proof0⟩,
  ⟨4, 2, game0, [], proof0⟩,
  ⟨5, 2, game0, [], proof0⟩] (by decide +kernel)

def game75 : Targets := [[0, 1, 2], [2, 3, 4], [5, 6], [4, 5, 7], [2, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof75 : Guarded game75 := Binary.certify game75 [
  ⟨0, 2, game2, [4, 7, 5, 6], proof2⟩,
  ⟨1, 2, game2, [4, 7, 5, 6], proof2⟩,
  ⟨2, 5, game29, [0, 1, 3, 4, 6, 7], proof29⟩,
  ⟨3, 2, game2, [4, 7, 5, 6], proof2⟩,
  ⟨4, 5, game74, [0, 1, 2, 6, 7, 3], proof74⟩,
  ⟨5, 6, game6, [0, 1, 2, 7, 4, 3], proof6⟩,
  ⟨6, 5, game74, [0, 1, 2, 3, 4, 7], proof74⟩,
  ⟨7, 5, game74, [0, 1, 2, 3, 4, 6], proof74⟩] (by decide +kernel)

def game76 : Targets := [[0, 1, 2], [1, 3, 4], [2, 5, 6], [3, 5, 7], [4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof76 : Guarded game76 := Binary.certify game76 [
  ⟨0, 1, game21, [2, 5, 6, 3, 7, 4], proof21⟩,
  ⟨1, 2, game22, [5, 7, 3, 6, 4], proof22⟩,
  ⟨2, 1, game22, [3, 7, 5, 4, 6], proof22⟩,
  ⟨3, 1, game22, [2, 6, 5, 4, 7], proof22⟩,
  ⟨4, 1, game22, [2, 5, 6, 3, 7], proof22⟩,
  ⟨5, 2, game22, [1, 4, 3, 6, 7], proof22⟩,
  ⟨6, 2, game22, [1, 3, 4, 5, 7], proof22⟩,
  ⟨7, 3, game6, [0, 1, 2, 4, 6, 5], proof6⟩] (by decide +kernel)

def game77 : Targets := [[0, 1, 2], [3, 4, 5], [1, 6], [4, 7], [2, 5, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof77 : Guarded game77 := Binary.certify game77 [
  ⟨0, 1, game24, [2, 6, 5, 7, 3, 4], proof24⟩,
  ⟨1, 6, game27, [0, 2, 3, 5, 4, 7], proof27⟩,
  ⟨2, 1, game22, [3, 5, 4, 6, 7], proof22⟩,
  ⟨3, 4, game24, [5, 7, 2, 6, 0, 1], proof24⟩,
  ⟨4, 7, game27, [3, 5, 0, 2, 1, 6], proof27⟩,
  ⟨5, 4, game22, [0, 2, 1, 7, 6], proof22⟩,
  ⟨6, 1, game22, [2, 5, 7, 3, 4], proof22⟩,
  ⟨7, 4, game22, [0, 2, 1, 5, 6], proof22⟩] (by decide +kernel)

def game78 : Targets := [[0, 1, 2], [3, 4], [1, 5, 6], [3, 5, 7], [2, 4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof78 : Guarded game78 := Binary.certify game78 [
  ⟨0, 1, game24, [2, 6, 7, 4, 5, 3], proof24⟩,
  ⟨1, 3, game23, [4, 7, 2, 6, 0, 5], proof23⟩,
  ⟨2, 1, game22, [5, 7, 3, 6, 4], proof22⟩,
  ⟨3, 4, game6, [0, 2, 1, 7, 5, 6], proof6⟩,
  ⟨4, 3, game21, [0, 1, 2, 5, 6, 7], proof21⟩,
  ⟨5, 3, game24, [4, 7, 2, 6, 0, 1], proof24⟩,
  ⟨6, 1, game22, [2, 7, 4, 5, 3], proof22⟩,
  ⟨7, 3, game21, [0, 1, 2, 5, 6, 4], proof21⟩] (by decide +kernel)

def game79 : Targets := [[0, 1, 2], [3, 4], [2, 7], [4, 5, 6, 7], [2, 6, 8]]
set_option maxHeartbeats 5000000 in
theorem proof79 : Guarded game79 := Binary.certify game79 [
  ⟨0, 2, game14, [5, 6, 7, 4, 3], proof14⟩,
  ⟨1, 2, game14, [5, 6, 7, 4, 3], proof14⟩,
  ⟨2, 7, game29, [0, 1, 3, 4, 6, 8], proof29⟩,
  ⟨3, 4, game74, [0, 1, 2, 6, 8, 7], proof74⟩,
  ⟨4, 3, game57, [0, 1, 2, 5, 6, 7, 8], proof57⟩,
  ⟨5, 2, game2, [6, 7, 4, 3], proof2⟩,
  ⟨6, 2, game2, [5, 7, 4, 3], proof2⟩,
  ⟨7, 2, game2, [5, 6, 4, 3], proof2⟩,
  ⟨8, 2, game14, [5, 6, 7, 4, 3], proof14⟩] (by decide +kernel)

def game80 : Targets := [[0, 1, 2, 3], [1, 4], [5, 6], [2, 5, 7], [3, 4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof80 : Guarded game80 := Binary.certify game80 [
  ⟨0, 1, game24, [3, 4, 7, 6, 2, 5], proof24⟩,
  ⟨1, 4, game6, [0, 3, 2, 6, 5, 7], proof6⟩,
  ⟨2, 5, game24, [6, 7, 3, 4, 0, 1], proof24⟩,
  ⟨3, 1, game22, [2, 7, 5, 4, 6], proof22⟩,
  ⟨4, 1, game22, [2, 7, 5, 3, 6], proof22⟩,
  ⟨5, 6, game23, [0, 3, 1, 2, 4, 7], proof23⟩,
  ⟨6, 5, game24, [0, 2, 3, 1, 7, 4], proof24⟩,
  ⟨7, 5, game24, [0, 2, 3, 1, 6, 4], proof24⟩] (by decide +kernel)

def game81 : Targets := [[0, 1, 2, 3], [4, 5], [1, 4, 6], [2, 5, 7], [3, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof81 : Guarded game81 := Binary.certify game81 [
  ⟨0, 1, game6, [3, 6, 7, 4, 5, 2], proof6⟩,
  ⟨1, 4, game21, [0, 2, 3, 5, 7, 6], proof21⟩,
  ⟨2, 4, game6, [0, 1, 3, 5, 7, 6], proof6⟩,
  ⟨3, 4, game6, [0, 1, 2, 6, 7, 5], proof6⟩,
  ⟨4, 5, game24, [0, 2, 3, 1, 7, 6], proof24⟩,
  ⟨5, 4, game24, [0, 1, 3, 2, 6, 7], proof24⟩,
  ⟨6, 4, game24, [0, 1, 2, 3, 5, 7], proof24⟩,
  ⟨7, 4, game23, [0, 1, 2, 3, 5, 6], proof23⟩] (by decide +kernel)

def game82 : Targets := [[0, 1, 2, 3], [1, 4, 5], [3, 5, 6], [2, 6, 7], [6, 8, 9], [5, 10], [1, 7, 8, 10], [3, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof82 : Guarded game82 := Binary.certify game82 [
  ⟨0, 1, game75, [2, 7, 6, 8, 9, 10, 5, 3], proof75⟩,
  ⟨1, 5, game76, [0, 2, 3, 6, 7, 9, 10, 8], proof76⟩,
  ⟨2, 3, game77, [4, 5, 1, 9, 6, 8, 10, 7], proof77⟩,
  ⟨3, 5, game78, [0, 2, 1, 9, 10, 6, 7, 8], proof78⟩,
  ⟨4, 1, game75, [2, 7, 6, 8, 9, 10, 5, 3], proof75⟩,
  ⟨5, 10, game79, [8, 9, 6, 4, 1, 0, 2, 3, 7], proof79⟩,
  ⟨6, 5, game80, [0, 2, 3, 1, 7, 9, 8, 10], proof80⟩,
  ⟨7, 5, game25, [0, 2, 1, 3, 6, 10, 8, 9], proof25⟩,
  ⟨8, 5, game81, [0, 2, 3, 1, 6, 9, 7, 10], proof81⟩,
  ⟨9, 3, game77, [2, 6, 7, 4, 5, 1, 8, 10], proof77⟩,
  ⟨10, 5, game25, [0, 3, 1, 2, 9, 7, 8, 6], proof25⟩] (by decide +kernel)

def game83 : Targets := [[0, 1, 2], [3, 4], [1, 3, 5], [2, 4, 5]]
set_option maxHeartbeats 5000000 in
theorem proof83 : Guarded game83 := Binary.certify game83 [
  ⟨0, 1, game2, [2, 5, 4, 3], proof2⟩,
  ⟨1, 3, game2, [4, 5, 2, 0], proof2⟩,
  ⟨2, 3, game3, [0, 1, 4, 5], proof3⟩,
  ⟨3, 4, game2, [0, 2, 1, 5], proof2⟩,
  ⟨4, 3, game2, [0, 1, 2, 5], proof2⟩,
  ⟨5, 3, game2, [0, 1, 2, 4], proof2⟩] (by decide +kernel)

def game84 : Targets := [[0, 1], [2, 3, 4], [1, 5, 6], [3, 5, 7], [4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof84 : Guarded game84 := Binary.certify game84 [
  ⟨0, 1, game21, [2, 3, 4, 5, 7, 6], proof21⟩,
  ⟨1, 0, game83, [2, 3, 4, 5, 6, 7], proof83⟩,
  ⟨2, 1, game22, [5, 7, 3, 6, 4], proof22⟩,
  ⟨3, 5, game27, [0, 1, 6, 7, 4, 2], proof27⟩,
  ⟨4, 5, game29, [0, 1, 2, 3, 6, 7], proof29⟩,
  ⟨5, 1, game22, [2, 4, 3, 6, 7], proof22⟩,
  ⟨6, 1, game22, [2, 3, 4, 5, 7], proof22⟩,
  ⟨7, 5, game27, [0, 1, 2, 3, 4, 6], proof27⟩] (by decide +kernel)

def game85 : Targets := [[0, 1], [2, 3, 4], [5, 6], [3, 5, 7], [1, 4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof85 : Guarded game85 := Binary.certify game85 [
  ⟨0, 1, game6, [2, 4, 3, 6, 5, 7], proof6⟩,
  ⟨1, 0, game83, [2, 3, 4, 5, 6, 7], proof83⟩,
  ⟨2, 3, game23, [4, 7, 1, 6, 0, 5], proof23⟩,
  ⟨3, 5, game23, [6, 7, 1, 4, 0, 2], proof23⟩,
  ⟨4, 5, game27, [2, 3, 6, 7, 1, 0], proof27⟩,
  ⟨5, 6, game27, [0, 1, 2, 4, 3, 7], proof27⟩,
  ⟨6, 5, game6, [2, 3, 4, 0, 1, 7], proof6⟩,
  ⟨7, 5, game6, [2, 3, 4, 0, 1, 6], proof6⟩] (by decide +kernel)

def game86 : Targets := [[0, 1], [2, 3], [4, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof86 : Guarded game86 := Binary.certify game86 [
  ⟨0, 1, game9, [2, 3, 4, 5, 6], proof9⟩,
  ⟨1, 0, game9, [2, 3, 4, 5, 6], proof9⟩,
  ⟨2, 3, game9, [0, 1, 4, 5, 6], proof9⟩,
  ⟨3, 2, game9, [0, 1, 4, 5, 6], proof9⟩,
  ⟨4, 0, game3, [2, 3, 5, 6], proof3⟩,
  ⟨5, 0, game3, [2, 3, 4, 6], proof3⟩,
  ⟨6, 0, game3, [2, 3, 4, 5], proof3⟩] (by decide +kernel)

def game87 : Targets := [[0, 1, 2], [3, 4, 5], [5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof87 : Guarded game87 := Binary.certify game87 [
  ⟨0, 5, game1, [1, 2], proof1⟩,
  ⟨1, 5, game1, [0, 2], proof1⟩,
  ⟨2, 5, game1, [0, 1], proof1⟩,
  ⟨3, 5, game5, [0, 1, 2], proof5⟩,
  ⟨4, 5, game5, [0, 1, 2], proof5⟩,
  ⟨5, 6, game9, [3, 4, 0, 1, 2], proof9⟩,
  ⟨6, 5, game5, [0, 1, 2], proof5⟩] (by decide +kernel)

def game88 : Targets := [[0, 1, 2], [3, 4, 5], [6, 7], [2, 6, 8], [5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof88 : Guarded game88 := Binary.certify game88 [
  ⟨0, 2, game6, [3, 4, 5, 6, 7, 8], proof6⟩,
  ⟨1, 2, game6, [3, 4, 5, 6, 7, 8], proof6⟩,
  ⟨2, 6, game11, [0, 1, 3, 4, 5, 7, 8], proof11⟩,
  ⟨3, 5, game6, [0, 1, 2, 7, 6, 8], proof6⟩,
  ⟨4, 5, game6, [0, 1, 2, 7, 6, 8], proof6⟩,
  ⟨5, 6, game86, [3, 4, 7, 8, 0, 1, 2], proof86⟩,
  ⟨6, 7, game87, [3, 4, 5, 0, 1, 2, 8], proof87⟩,
  ⟨7, 6, game87, [0, 1, 2, 3, 4, 5, 8], proof87⟩,
  ⟨8, 6, game87, [0, 1, 2, 3, 4, 5, 7], proof87⟩] (by decide +kernel)

def game89 : Targets := [[0, 1, 2], [3, 4, 5], [1, 6], [2, 4, 7], [5, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof89 : Guarded game89 := Binary.certify game89 [
  ⟨0, 1, game21, [2, 4, 7, 3, 5, 6], proof21⟩,
  ⟨1, 6, game6, [3, 5, 4, 0, 2, 7], proof6⟩,
  ⟨2, 1, game22, [3, 5, 4, 6, 7], proof22⟩,
  ⟨3, 1, game22, [2, 7, 4, 6, 5], proof22⟩,
  ⟨4, 6, game27, [3, 5, 0, 1, 2, 7], proof27⟩,
  ⟨5, 6, game6, [0, 1, 2, 3, 4, 7], proof6⟩,
  ⟨6, 1, game22, [2, 4, 7, 3, 5], proof22⟩,
  ⟨7, 6, game50, [0, 1, 2, 3, 5, 4], proof50⟩] (by decide +kernel)

def game90 : Targets := [[0, 1, 2], [3, 4, 5], [4, 6], [2, 5, 6]]
set_option maxHeartbeats 5000000 in
theorem proof90 : Guarded game90 := Binary.certify game90 [
  ⟨0, 2, game2, [3, 5, 4, 6], proof2⟩,
  ⟨1, 2, game2, [3, 5, 4, 6], proof2⟩,
  ⟨2, 4, game3, [0, 1, 5, 6], proof3⟩,
  ⟨3, 4, game4, [0, 1, 2, 5, 6], proof4⟩,
  ⟨4, 6, game9, [3, 5, 0, 1, 2], proof9⟩,
  ⟨5, 4, game2, [0, 1, 2, 6], proof2⟩,
  ⟨6, 4, game2, [0, 1, 2, 5], proof2⟩] (by decide +kernel)

def game91 : Targets := [[0, 1, 2], [3, 4], [5, 6, 7], [6, 8], [2, 4, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof91 : Guarded game91 := Binary.certify game91 [
  ⟨0, 2, game27, [3, 4, 5, 7, 6, 8], proof27⟩,
  ⟨1, 2, game27, [3, 4, 5, 7, 6, 8], proof27⟩,
  ⟨2, 4, game27, [0, 1, 5, 7, 6, 8], proof27⟩,
  ⟨3, 4, game87, [0, 1, 2, 5, 7, 6, 8], proof87⟩,
  ⟨4, 3, game90, [0, 1, 2, 5, 6, 7, 8], proof90⟩,
  ⟨5, 6, game16, [0, 1, 2, 7, 8, 4, 3], proof16⟩,
  ⟨6, 8, game86, [3, 4, 5, 7, 0, 1, 2], proof86⟩,
  ⟨7, 6, game6, [0, 1, 2, 3, 4, 8], proof6⟩,
  ⟨8, 6, game6, [0, 1, 2, 3, 4, 7], proof6⟩] (by decide +kernel)

def game92 : Targets := [[0, 1, 2], [3, 4, 5], [6, 7, 8], [1, 4, 6, 9], [5, 8, 9], [5, 10], [4, 7, 10], [2, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof92 : Guarded game92 := Binary.certify game92 [
  ⟨0, 5, game78, [8, 7, 6, 2, 1, 10, 4, 9], proof78⟩,
  ⟨1, 5, game84, [0, 2, 8, 6, 7, 9, 10, 4], proof84⟩,
  ⟨2, 5, game85, [0, 1, 8, 7, 6, 10, 9, 4], proof85⟩,
  ⟨3, 4, game88, [0, 1, 2, 6, 7, 8, 10, 5, 9], proof88⟩,
  ⟨4, 5, game89, [8, 7, 6, 0, 1, 2, 10, 9], proof89⟩,
  ⟨5, 10, game91, [0, 2, 1, 3, 4, 7, 8, 6, 9], proof91⟩,
  ⟨6, 5, game84, [8, 7, 0, 1, 2, 4, 10, 9], proof84⟩,
  ⟨7, 5, game85, [8, 6, 0, 2, 1, 10, 4, 9], proof85⟩,
  ⟨8, 5, game78, [0, 2, 1, 7, 6, 10, 9, 4], proof78⟩,
  ⟨9, 5, game89, [0, 2, 1, 8, 6, 7, 10, 4], proof89⟩,
  ⟨10, 5, game77, [0, 2, 1, 8, 7, 6, 9, 4], proof77⟩] (by decide +kernel)

def game93 : Targets := [[0, 1, 2], [3, 4, 5], [0, 3, 6, 7], [1, 6, 8], [5, 7, 8], [4, 6, 9], [2, 7, 9], [8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof93 : Guarded game93 := Binary.certify game93 [
  ⟨0, 8, game84, [1, 2, 5, 3, 4, 7, 9, 6], proof84⟩,
  ⟨1, 8, game78, [5, 4, 3, 2, 0, 9, 6, 7], proof78⟩,
  ⟨2, 8, game85, [1, 0, 5, 4, 3, 9, 7, 6], proof85⟩,
  ⟨3, 8, game84, [5, 4, 1, 0, 2, 6, 9, 7], proof84⟩,
  ⟨4, 8, game85, [5, 3, 1, 2, 0, 9, 6, 7], proof85⟩,
  ⟨5, 8, game78, [1, 2, 0, 4, 3, 9, 7, 6], proof78⟩,
  ⟨6, 8, game89, [5, 4, 3, 1, 0, 2, 9, 7], proof89⟩,
  ⟨7, 8, game89, [1, 2, 0, 5, 3, 4, 9, 6], proof89⟩,
  ⟨8, 9, game77, [2, 1, 0, 4, 5, 3, 6, 7], proof77⟩,
  ⟨9, 8, game77, [1, 2, 0, 5, 4, 3, 7, 6], proof77⟩] (by decide +kernel)

def game94 : Targets := [[0, 1], [2, 3], [4, 5, 6], [6, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof94 : Guarded game94 := Binary.certify game94 [
  ⟨0, 1, game11, [2, 3, 4, 5, 6, 7, 8], proof11⟩,
  ⟨1, 0, game11, [2, 3, 4, 5, 6, 7, 8], proof11⟩,
  ⟨2, 3, game11, [0, 1, 4, 5, 6, 7, 8], proof11⟩,
  ⟨3, 2, game11, [0, 1, 4, 5, 6, 7, 8], proof11⟩,
  ⟨4, 6, game3, [0, 1, 2, 3], proof3⟩,
  ⟨5, 6, game3, [0, 1, 2, 3], proof3⟩,
  ⟨6, 0, game29, [2, 3, 4, 5, 7, 8], proof29⟩,
  ⟨7, 6, game3, [0, 1, 2, 3], proof3⟩,
  ⟨8, 6, game3, [0, 1, 2, 3], proof3⟩] (by decide +kernel)

def game95 : Targets := [[0, 1, 2], [1, 3, 4], [5, 6, 7], [5, 8, 9], [2, 6, 10], [4, 8, 10], [1, 7, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof95 : Guarded game95 := Binary.certify game95 [
  ⟨0, 1, game36, [2, 6, 10, 7, 5, 4, 8, 9], proof36⟩,
  ⟨1, 10, game94, [0, 2, 3, 4, 6, 7, 5, 8, 9], proof94⟩,
  ⟨2, 1, game38, [9, 5, 8, 7, 6, 4, 10], proof38⟩,
  ⟨3, 1, game36, [2, 6, 10, 7, 5, 4, 8, 9], proof36⟩,
  ⟨4, 1, game38, [7, 5, 6, 9, 8, 2, 10], proof38⟩,
  ⟨5, 10, game94, [6, 7, 8, 9, 0, 2, 1, 3, 4], proof94⟩,
  ⟨6, 10, game12, [0, 2, 1, 3, 4, 8, 9, 5, 7], proof12⟩,
  ⟨7, 1, game38, [4, 8, 10, 9, 5, 2, 6], proof38⟩,
  ⟨8, 10, game12, [0, 2, 1, 3, 4, 6, 7, 5, 9], proof12⟩,
  ⟨9, 1, game38, [2, 6, 10, 7, 5, 4, 8], proof38⟩,
  ⟨10, 2, game89, [3, 4, 1, 6, 7, 5, 8, 9], proof89⟩] (by decide +kernel)

end Cube5.Pattern

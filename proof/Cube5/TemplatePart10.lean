import Cube5.TemplatePart9

namespace Cube5.Pattern

def game320 : Targets := [[0, 1, 2, 3], [4, 5], [3, 7], [2, 5, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof320 : Guarded game320 := Binary.certify game320 [
  ⟨0, 2, game3, [3, 7, 4, 5], proof3⟩,
  ⟨1, 2, game3, [3, 7, 4, 5], proof3⟩,
  ⟨2, 3, game2, [6, 7, 5, 4], proof2⟩,
  ⟨3, 7, game9, [4, 5, 0, 1, 2], proof9⟩,
  ⟨4, 5, game14, [0, 1, 2, 3, 7], proof14⟩,
  ⟨5, 4, game24, [0, 1, 2, 3, 6, 7], proof24⟩,
  ⟨6, 2, game3, [3, 7, 4, 5], proof3⟩,
  ⟨7, 3, game2, [2, 6, 5, 4], proof2⟩] (by decide +kernel)

def game321 : Targets := [[0, 1], [2, 3, 4, 5], [0, 2, 6, 7], [1, 3, 6, 8], [7, 8], [4, 7, 9], [5, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof321 : Guarded game321 := Binary.certify game321 [
  ⟨0, 1, game246, [3, 2, 5, 4, 6, 7, 9, 8], proof246⟩,
  ⟨1, 0, game246, [2, 3, 4, 5, 6, 8, 9, 7], proof246⟩,
  ⟨2, 7, game300, [0, 1, 4, 5, 3, 9, 8, 6], proof300⟩,
  ⟨3, 7, game7, [2, 4, 5, 0, 1, 9, 8, 6], proof7⟩,
  ⟨4, 7, game300, [0, 1, 2, 5, 3, 9, 8, 6], proof300⟩,
  ⟨5, 7, game214, [2, 4, 3, 0, 1, 9, 8, 6], proof214⟩,
  ⟨6, 7, game319, [2, 4, 5, 3, 0, 1, 9, 8], proof319⟩,
  ⟨7, 8, game45, [3, 5, 4, 2, 9, 1, 0, 6], proof45⟩,
  ⟨8, 7, game45, [2, 4, 5, 3, 9, 0, 1, 6], proof45⟩,
  ⟨9, 7, game320, [2, 4, 3, 5, 0, 1, 6, 8], proof320⟩] (by decide +kernel)

def game322 : Targets := [[0, 1, 2, 3], [3, 6], [4, 5, 6], [3, 5, 7]]
set_option maxHeartbeats 5000000 in
theorem proof322 : Guarded game322 := Binary.certify game322 [
  ⟨0, 3, game5, [4, 5, 6], proof5⟩,
  ⟨1, 3, game5, [4, 5, 6], proof5⟩,
  ⟨2, 3, game5, [4, 5, 6], proof5⟩,
  ⟨3, 6, game9, [5, 7, 0, 1, 2], proof9⟩,
  ⟨4, 3, game1, [5, 6], proof1⟩,
  ⟨5, 3, game1, [4, 6], proof1⟩,
  ⟨6, 3, game1, [4, 5], proof1⟩,
  ⟨7, 3, game5, [4, 5, 6], proof5⟩] (by decide +kernel)

def game323 : Targets := [[0, 1, 2, 3], [3, 4, 5], [5, 7], [3, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof323 : Guarded game323 := Binary.certify game323 [
  ⟨0, 3, game1, [5, 7], proof1⟩,
  ⟨1, 3, game1, [5, 7], proof1⟩,
  ⟨2, 3, game1, [5, 7], proof1⟩,
  ⟨3, 5, game9, [6, 7, 0, 1, 2], proof9⟩,
  ⟨4, 3, game1, [5, 7], proof1⟩,
  ⟨5, 7, game14, [0, 1, 2, 3, 4], proof14⟩,
  ⟨6, 3, game1, [5, 7], proof1⟩,
  ⟨7, 5, game14, [0, 1, 2, 3, 6], proof14⟩] (by decide +kernel)

def game324 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [2, 4, 7], [3, 6, 8], [5, 7, 8], [6, 9], [2, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof324 : Guarded game324 := Binary.certify game324 [
  ⟨0, 2, game157, [1, 4, 5, 6, 7, 8, 3, 9], proof157⟩,
  ⟨1, 6, game158, [0, 3, 2, 5, 7, 8, 4, 9], proof158⟩,
  ⟨2, 8, game214, [0, 3, 1, 7, 4, 9, 6, 5], proof214⟩,
  ⟨3, 6, game158, [0, 1, 2, 5, 7, 8, 4, 9], proof158⟩,
  ⟨4, 6, game322, [0, 1, 3, 2, 5, 8, 7, 9], proof322⟩,
  ⟨5, 6, game323, [0, 1, 3, 2, 4, 7, 9, 8], proof323⟩,
  ⟨6, 9, game25, [0, 3, 1, 2, 8, 4, 5, 7], proof25⟩,
  ⟨7, 8, game320, [0, 3, 1, 2, 9, 6, 5, 4], proof320⟩,
  ⟨8, 9, game80, [0, 3, 2, 1, 6, 7, 5, 4], proof80⟩,
  ⟨9, 6, game322, [0, 1, 3, 2, 5, 7, 8, 4], proof322⟩] (by decide +kernel)

def game325 : Targets := [[0, 1, 2], [3, 4, 5], [2, 5, 7], [2, 8], [4, 6, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof325 : Guarded game325 := Binary.certify game325 [
  ⟨0, 2, game18, [6, 7, 8, 4, 3, 5], proof18⟩,
  ⟨1, 2, game18, [6, 7, 8, 4, 3, 5], proof18⟩,
  ⟨2, 8, game27, [0, 1, 3, 4, 5, 7], proof27⟩,
  ⟨3, 2, game14, [6, 7, 8, 4, 5], proof14⟩,
  ⟨4, 2, game9, [3, 5, 6, 7, 8], proof9⟩,
  ⟨5, 2, game14, [6, 7, 8, 4, 3], proof14⟩,
  ⟨6, 2, game4, [3, 5, 4, 7, 8], proof4⟩,
  ⟨7, 2, game4, [3, 5, 4, 6, 8], proof4⟩,
  ⟨8, 2, game4, [3, 5, 4, 6, 7], proof4⟩] (by decide +kernel)

def game326 : Targets := [[0, 1, 2, 3], [0, 4, 5, 6], [6, 7], [1, 7, 8], [3, 9], [2, 5, 7, 9], [3, 6, 8, 10], [4, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof326 : Guarded game326 := Binary.certify game326 [
  ⟨0, 3, game297, [1, 8, 7, 10, 9, 4, 2, 5, 6], proof297⟩,
  ⟨1, 6, game260, [4, 10, 9, 8, 7, 0, 2, 3, 5], proof260⟩,
  ⟨2, 3, game325, [1, 8, 7, 10, 4, 9, 0, 5, 6], proof325⟩,
  ⟨3, 9, game124, [4, 5, 0, 6, 2, 1, 10, 8, 7], proof124⟩,
  ⟨4, 3, game260, [1, 8, 7, 10, 9, 0, 5, 6, 2], proof260⟩,
  ⟨5, 3, game98, [1, 8, 7, 10, 4, 9, 0, 6, 2], proof98⟩,
  ⟨6, 7, game124, [1, 2, 0, 3, 5, 4, 8, 10, 9], proof124⟩,
  ⟨7, 6, game79, [4, 10, 9, 8, 1, 0, 2, 3, 5], proof79⟩,
  ⟨8, 6, game256, [4, 10, 9, 0, 2, 1, 3, 5, 7], proof256⟩,
  ⟨9, 3, game79, [1, 8, 7, 10, 4, 0, 5, 6, 2], proof79⟩,
  ⟨10, 3, game256, [1, 8, 7, 0, 5, 4, 6, 2, 9], proof256⟩] (by decide +kernel)

def game327 : Targets := [[0, 1, 2, 3], [1, 4, 5], [2, 6, 7], [5, 6, 8], [7, 8], [1, 7, 9], [3, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof327 : Guarded game327 := Binary.certify game327 [
  ⟨0, 1, game57, [3, 9, 8, 2, 6, 7, 5], proof57⟩,
  ⟨1, 7, game7, [0, 2, 3, 4, 5, 9, 8, 6], proof7⟩,
  ⟨2, 7, game36, [0, 1, 3, 4, 5, 9, 8, 6], proof36⟩,
  ⟨3, 7, game7, [0, 2, 1, 9, 8, 4, 5, 6], proof7⟩,
  ⟨4, 1, game57, [3, 9, 8, 2, 6, 7, 5], proof57⟩,
  ⟨5, 7, game45, [0, 2, 1, 3, 4, 6, 8, 9], proof45⟩,
  ⟨6, 7, game46, [0, 2, 1, 3, 4, 5, 9, 8], proof46⟩,
  ⟨7, 8, game161, [0, 3, 1, 2, 4, 5, 6, 9], proof161⟩,
  ⟨8, 7, game45, [0, 2, 3, 1, 9, 6, 5, 4], proof45⟩,
  ⟨9, 7, game40, [0, 2, 1, 3, 4, 5, 6, 8], proof40⟩] (by decide +kernel)

def game328 : Targets := [[0, 1, 2], [3, 4], [2, 5, 6], [3, 5, 7], [4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof328 : Guarded game328 := Binary.certify game328 [
  ⟨0, 2, game22, [5, 7, 3, 6, 4], proof22⟩,
  ⟨1, 2, game22, [5, 7, 3, 6, 4], proof22⟩,
  ⟨2, 3, game27, [0, 1, 4, 7, 6, 5], proof27⟩,
  ⟨3, 4, game6, [0, 1, 2, 7, 5, 6], proof6⟩,
  ⟨4, 3, game6, [0, 1, 2, 7, 6, 5], proof6⟩,
  ⟨5, 3, game50, [0, 1, 2, 4, 7, 6], proof50⟩,
  ⟨6, 3, game27, [4, 7, 0, 1, 2, 5], proof27⟩,
  ⟨7, 3, game6, [0, 1, 2, 4, 6, 5], proof6⟩] (by decide +kernel)

def game329 : Targets := [[0, 1, 2], [1, 3, 4, 5], [2, 6, 7, 8], [4, 6, 9], [5, 8, 9], [2, 5, 10], [4, 7, 10], [9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof329 : Guarded game329 := Binary.certify game329 [
  ⟨0, 2, game121, [1, 3, 5, 4, 8, 9, 7, 10, 6], proof121⟩,
  ⟨1, 5, game129, [0, 2, 8, 6, 7, 9, 10, 4], proof129⟩,
  ⟨2, 5, game228, [0, 1, 8, 6, 7, 9, 10, 4], proof228⟩,
  ⟨3, 4, game219, [6, 7, 2, 8, 0, 1, 9, 10, 5], proof219⟩,
  ⟨4, 9, game154, [6, 8, 2, 7, 3, 1, 5, 0, 10], proof154⟩,
  ⟨5, 9, game172, [6, 8, 2, 7, 3, 1, 4, 0, 10], proof172⟩,
  ⟨6, 4, game75, [0, 1, 2, 7, 8, 9, 10, 5], proof75⟩,
  ⟨7, 4, game75, [0, 1, 2, 6, 8, 9, 10, 5], proof75⟩,
  ⟨8, 5, game328, [0, 1, 2, 9, 10, 6, 7, 4], proof328⟩,
  ⟨9, 10, game140, [0, 1, 2, 3, 4, 5, 7, 6, 8], proof140⟩,
  ⟨10, 9, game144, [6, 8, 2, 7, 3, 1, 4, 5, 0], proof144⟩] (by decide +kernel)

def game330 : Targets := [[0, 1, 2], [3, 4, 5], [1, 3, 6, 7], [4, 6, 8], [7, 8], [5, 7, 9], [2, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof330 : Guarded game330 := Binary.certify game330 [
  ⟨0, 7, game7, [3, 5, 4, 1, 2, 6, 8, 9], proof7⟩,
  ⟨1, 7, game7, [3, 5, 4, 0, 2, 6, 8, 9], proof7⟩,
  ⟨2, 7, game31, [0, 1, 3, 5, 4, 9, 8, 6], proof31⟩,
  ⟨3, 7, game7, [0, 1, 2, 5, 4, 9, 8, 6], proof7⟩,
  ⟨4, 7, game31, [3, 5, 0, 1, 2, 6, 8, 9], proof31⟩,
  ⟨5, 7, game7, [0, 1, 2, 3, 4, 9, 8, 6], proof7⟩,
  ⟨6, 7, game34, [0, 1, 2, 3, 5, 4, 9, 8], proof34⟩,
  ⟨7, 8, game7, [0, 2, 1, 9, 5, 6, 3, 4], proof7⟩,
  ⟨8, 7, game28, [0, 1, 2, 3, 5, 4, 9, 6], proof28⟩,
  ⟨9, 7, game34, [3, 5, 4, 0, 1, 2, 6, 8], proof34⟩] (by decide +kernel)

def game331 : Targets := [[0, 1], [0, 2, 3, 4], [2, 5, 6, 7], [3, 5, 8], [1, 4, 7, 9], [6, 8, 9], [7, 10], [3, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof331 : Guarded game331 := Binary.certify game331 [
  ⟨0, 1, game58, [4, 2, 3, 7, 10, 6, 9, 8, 5], proof58⟩,
  ⟨1, 0, game233, [2, 7, 5, 6, 4, 9, 8, 3, 10], proof233⟩,
  ⟨2, 10, game211, [0, 1, 3, 4, 5, 8, 6, 7, 9], proof211⟩,
  ⟨3, 10, game223, [0, 1, 8, 5, 4, 2, 9, 6, 7], proof223⟩,
  ⟨4, 9, game155, [10, 7, 1, 0, 8, 5, 3, 6, 2], proof155⟩,
  ⟨5, 7, game61, [2, 4, 0, 3, 1, 6, 9, 8, 10], proof61⟩,
  ⟨6, 7, game259, [2, 4, 0, 3, 1, 5, 8, 10, 9], proof259⟩,
  ⟨7, 10, game211, [1, 0, 9, 4, 6, 8, 5, 2, 3], proof211⟩,
  ⟨8, 9, game116, [1, 0, 10, 7, 4, 2, 3, 6, 5], proof116⟩,
  ⟨9, 10, game223, [1, 0, 8, 6, 4, 7, 3, 5, 2], proof223⟩,
  ⟨10, 7, game61, [2, 4, 0, 3, 1, 6, 8, 9, 5], proof61⟩] (by decide +kernel)

def game332 : Targets := [[0, 1, 2], [0, 3, 4], [1, 5, 6], [3, 7, 8], [4, 6, 9], [2, 5, 7, 9], [8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof332 : Guarded game332 := Binary.certify game332 [
  ⟨0, 9, game28, [5, 6, 1, 7, 8, 3, 2, 4], proof28⟩,
  ⟨1, 9, game31, [5, 6, 7, 8, 3, 2, 0, 4], proof31⟩,
  ⟨2, 9, game34, [7, 8, 3, 5, 6, 1, 4, 0], proof34⟩,
  ⟨3, 9, game31, [7, 8, 5, 6, 1, 4, 0, 2], proof31⟩,
  ⟨4, 9, game34, [5, 6, 1, 7, 8, 3, 2, 0], proof34⟩,
  ⟨5, 9, game7, [7, 8, 3, 6, 1, 4, 0, 2], proof7⟩,
  ⟨6, 9, game7, [7, 8, 3, 5, 1, 4, 0, 2], proof7⟩,
  ⟨7, 9, game7, [5, 6, 1, 8, 3, 2, 0, 4], proof7⟩,
  ⟨8, 9, game7, [5, 6, 1, 7, 3, 2, 0, 4], proof7⟩,
  ⟨9, 8, game89, [3, 4, 0, 7, 2, 5, 6, 1], proof89⟩] (by decide +kernel)

def game333 : Targets := [[0, 1, 2, 3], [1, 4, 5, 6], [2, 4, 7], [3, 5, 8], [6, 7, 8], [1, 9], [3, 7, 9]]
set_option maxHeartbeats 5000000 in
theorem proof333 : Guarded game333 := Binary.certify game333 [
  ⟨0, 1, game158, [2, 4, 7, 5, 3, 8, 9, 6], proof158⟩,
  ⟨1, 9, game76, [0, 2, 3, 4, 7, 5, 8, 6], proof76⟩,
  ⟨2, 3, game55, [9, 1, 8, 6, 7, 5, 4], proof55⟩,
  ⟨3, 7, game161, [4, 6, 1, 5, 0, 2, 8, 9], proof161⟩,
  ⟨4, 7, game157, [0, 2, 3, 1, 8, 5, 6, 9], proof157⟩,
  ⟨5, 1, game174, [2, 4, 7, 6, 8, 9, 3], proof174⟩,
  ⟨6, 1, game57, [2, 4, 7, 5, 3, 8, 9], proof57⟩,
  ⟨7, 9, game80, [0, 2, 3, 1, 4, 8, 6, 5], proof80⟩,
  ⟨8, 3, game55, [9, 1, 2, 4, 7, 5, 6], proof55⟩,
  ⟨9, 1, game57, [2, 4, 7, 5, 8, 3, 6], proof57⟩] (by decide +kernel)

def game334 : Targets := [[0, 1], [2, 3, 4, 5], [0, 2, 6, 7], [1, 3, 6, 8], [6, 9], [4, 7, 9], [5, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof334 : Guarded game334 := Binary.certify game334 [
  ⟨0, 1, game246, [3, 5, 2, 4, 8, 9, 7, 6], proof246⟩,
  ⟨1, 0, game246, [2, 4, 3, 5, 7, 9, 8, 6], proof246⟩,
  ⟨2, 6, game315, [0, 1, 3, 4, 5, 7, 9, 8], proof315⟩,
  ⟨3, 6, game315, [0, 1, 2, 4, 5, 7, 9, 8], proof315⟩,
  ⟨4, 6, game31, [0, 1, 2, 3, 5, 7, 9, 8], proof31⟩,
  ⟨5, 6, game31, [0, 1, 2, 3, 4, 8, 9, 7], proof31⟩,
  ⟨6, 9, game46, [4, 5, 2, 3, 7, 0, 8, 1], proof46⟩,
  ⟨7, 6, game316, [0, 1, 2, 3, 5, 4, 8, 9], proof316⟩,
  ⟨8, 6, game316, [0, 1, 2, 3, 4, 5, 7, 9], proof316⟩,
  ⟨9, 6, game62, [0, 1, 2, 3, 4, 5, 7, 8], proof62⟩] (by decide +kernel)

def game335 : Targets := [[0, 1, 2], [0, 3, 4, 5], [1, 6, 7], [3, 6, 8], [2, 5, 7, 8], [4, 7, 9], [8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof335 : Guarded game335 := Binary.certify game335 [
  ⟨0, 7, game31, [1, 2, 4, 5, 3, 9, 8, 6], proof31⟩,
  ⟨1, 7, game45, [4, 5, 0, 3, 2, 9, 8, 6], proof45⟩,
  ⟨2, 7, game45, [4, 5, 0, 3, 1, 9, 8, 6], proof45⟩,
  ⟨3, 8, game36, [2, 0, 1, 5, 4, 6, 7, 9], proof36⟩,
  ⟨4, 7, game7, [1, 2, 0, 9, 8, 5, 3, 6], proof7⟩,
  ⟨5, 7, game7, [1, 2, 0, 9, 8, 4, 3, 6], proof7⟩,
  ⟨6, 8, game46, [3, 5, 0, 4, 2, 1, 9, 7], proof46⟩,
  ⟨7, 8, game45, [3, 5, 4, 0, 9, 6, 1, 2], proof45⟩,
  ⟨8, 9, game25, [4, 3, 0, 5, 6, 2, 1, 7], proof25⟩,
  ⟨9, 8, game40, [3, 5, 0, 4, 2, 1, 6, 7], proof40⟩] (by decide +kernel)

def game336 : Targets := [[0, 1, 2], [1, 3, 4, 5], [3, 6, 7], [2, 5, 8], [4, 6, 8], [2, 6, 9], [5, 7, 9]]
set_option maxHeartbeats 5000000 in
theorem proof336 : Guarded game336 := Binary.certify game336 [
  ⟨0, 2, game250, [8, 4, 6, 9, 5, 7, 1, 3], proof250⟩,
  ⟨1, 2, game56, [8, 4, 6, 9, 5, 7, 3], proof56⟩,
  ⟨2, 5, game251, [0, 1, 3, 7, 6, 4, 8, 9], proof251⟩,
  ⟨3, 2, game38, [1, 4, 5, 8, 6, 9, 7], proof38⟩,
  ⟨4, 2, game32, [8, 6, 1, 5, 3, 9, 7], proof32⟩,
  ⟨5, 2, game32, [9, 7, 1, 4, 3, 8, 6], proof32⟩,
  ⟨6, 2, game55, [8, 4, 9, 5, 7, 1, 3], proof55⟩,
  ⟨7, 2, game55, [9, 5, 8, 4, 6, 1, 3], proof55⟩,
  ⟨8, 2, game43, [9, 5, 7, 1, 4, 3, 6], proof43⟩,
  ⟨9, 2, game43, [8, 4, 6, 1, 5, 3, 7], proof43⟩] (by decide +kernel)

def game337 : Targets := [[0, 1, 2, 3], [3, 4, 5], [6, 7], [5, 6, 8], [3, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof337 : Guarded game337 := Binary.certify game337 [
  ⟨0, 3, game2, [5, 8, 6, 7], proof2⟩,
  ⟨1, 3, game2, [5, 8, 6, 7], proof2⟩,
  ⟨2, 3, game2, [5, 8, 6, 7], proof2⟩,
  ⟨3, 6, game86, [4, 5, 7, 8, 0, 1, 2], proof86⟩,
  ⟨4, 3, game2, [5, 8, 6, 7], proof2⟩,
  ⟨5, 6, game201, [0, 1, 2, 3, 7, 8, 4], proof201⟩,
  ⟨6, 7, game272, [0, 1, 2, 3, 8, 5, 4], proof272⟩,
  ⟨7, 6, game201, [0, 1, 2, 3, 4, 5, 8], proof201⟩,
  ⟨8, 6, game201, [0, 1, 2, 3, 4, 5, 7], proof201⟩] (by decide +kernel)

def game338 : Targets := [[0, 1, 2, 3], [1, 4, 5], [1, 6, 7], [2, 5, 8], [3, 6, 8], [7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof338 : Guarded game338 := Binary.certify game338 [
  ⟨0, 1, game74, [2, 5, 8, 3, 6, 7], proof74⟩,
  ⟨1, 8, game86, [4, 5, 6, 7, 0, 2, 3], proof86⟩,
  ⟨2, 8, game199, [0, 3, 1, 4, 5, 6, 7], proof199⟩,
  ⟨3, 8, game199, [0, 2, 1, 4, 5, 6, 7], proof199⟩,
  ⟨4, 1, game74, [2, 5, 8, 3, 6, 7], proof74⟩,
  ⟨5, 8, game201, [0, 2, 3, 1, 6, 7, 4], proof201⟩,
  ⟨6, 8, game201, [0, 2, 3, 1, 4, 5, 7], proof201⟩,
  ⟨7, 8, game201, [0, 2, 3, 1, 4, 5, 6], proof201⟩,
  ⟨8, 7, game55, [6, 3, 4, 1, 5, 0, 2], proof55⟩] (by decide +kernel)

def game339 : Targets := [[0, 1, 2, 3], [1, 4, 5], [3, 5, 8], [6, 7, 8], [2, 4, 6, 9], [7, 9], [2, 8, 10], [5, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof339 : Guarded game339 := Binary.certify game339 [
  ⟨0, 2, game103, [1, 4, 5, 6, 8, 7, 3, 10, 9], proof103⟩,
  ⟨1, 5, game254, [0, 3, 2, 4, 9, 6, 10, 8, 7], proof254⟩,
  ⟨2, 9, game209, [6, 7, 8, 0, 1, 3, 4, 5, 10], proof209⟩,
  ⟨3, 5, game254, [0, 1, 2, 4, 9, 6, 10, 8, 7], proof254⟩,
  ⟨4, 5, game337, [0, 1, 3, 2, 10, 8, 7, 9, 6], proof337⟩,
  ⟨5, 9, game79, [6, 7, 8, 4, 1, 0, 2, 3, 10], proof79⟩,
  ⟨6, 9, game224, [4, 1, 5, 0, 2, 3, 10, 8, 7], proof224⟩,
  ⟨7, 9, game224, [4, 1, 5, 0, 2, 3, 10, 8, 6], proof224⟩,
  ⟨8, 9, game243, [6, 7, 10, 2, 4, 1, 5, 0, 3], proof243⟩,
  ⟨9, 7, game338, [0, 2, 1, 3, 6, 4, 8, 10, 5], proof338⟩,
  ⟨10, 9, game325, [6, 7, 8, 4, 1, 5, 0, 3, 2], proof325⟩] (by decide +kernel)

def game340 : Targets := [[0, 1, 2], [1, 3, 4, 5], [5, 7], [2, 4, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof340 : Guarded game340 := Binary.certify game340 [
  ⟨0, 1, game14, [2, 4, 6, 7, 5], proof14⟩,
  ⟨1, 2, game2, [3, 4, 5, 7], proof2⟩,
  ⟨2, 1, game2, [4, 6, 7, 5], proof2⟩,
  ⟨3, 1, game14, [2, 4, 6, 7, 5], proof14⟩,
  ⟨4, 1, game2, [2, 6, 7, 5], proof2⟩,
  ⟨5, 7, game4, [0, 2, 1, 3, 4], proof4⟩,
  ⟨6, 1, game2, [2, 4, 7, 5], proof2⟩,
  ⟨7, 5, game4, [0, 1, 2, 4, 6], proof4⟩] (by decide +kernel)

def game341 : Targets := [[0, 1, 2], [3, 4], [5, 6, 7], [2, 8], [1, 3, 5, 8], [2, 7, 9], [4, 6, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof341 : Guarded game341 := Binary.certify game341 [
  ⟨0, 2, game340, [7, 5, 6, 1, 8, 3, 9, 4], proof340⟩,
  ⟨1, 2, game43, [7, 6, 5, 9, 4, 8, 3], proof43⟩,
  ⟨2, 8, game30, [0, 1, 3, 4, 5, 6, 7, 9], proof30⟩,
  ⟨3, 4, game241, [6, 7, 5, 9, 2, 0, 1, 8], proof241⟩,
  ⟨4, 3, game288, [0, 1, 2, 5, 6, 7, 9, 8], proof288⟩,
  ⟨5, 2, game55, [7, 6, 1, 8, 3, 9, 4], proof55⟩,
  ⟨6, 2, game55, [7, 5, 9, 8, 4, 1, 3], proof55⟩,
  ⟨7, 2, game309, [1, 8, 3, 5, 9, 4, 6], proof309⟩,
  ⟨8, 2, game38, [7, 5, 6, 1, 3, 9, 4], proof38⟩,
  ⟨9, 2, game43, [7, 5, 6, 1, 3, 8, 4], proof43⟩] (by decide +kernel)

def game342 : Targets := [[0, 1, 2], [3, 4], [1, 3, 5, 6], [2, 6, 8], [4, 5, 7, 8], [1, 7, 9], [8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof342 : Guarded game342 := Binary.certify game342 [
  ⟨0, 1, game161, [5, 7, 8, 4, 2, 6, 3, 9], proof161⟩,
  ⟨1, 8, game30, [0, 2, 7, 9, 5, 6, 3, 4], proof30⟩,
  ⟨2, 8, game161, [5, 6, 1, 3, 7, 9, 4, 0], proof161⟩,
  ⟨3, 4, game178, [7, 1, 9, 0, 2, 5, 6, 8], proof178⟩,
  ⟨4, 3, game241, [0, 2, 1, 6, 8, 5, 7, 9], proof241⟩,
  ⟨5, 8, game159, [0, 2, 1, 7, 9, 4, 3, 6], proof159⟩,
  ⟨6, 8, game159, [0, 2, 1, 7, 9, 4, 3, 5], proof159⟩,
  ⟨7, 8, game161, [5, 6, 1, 3, 0, 2, 4, 9], proof161⟩,
  ⟨8, 9, game77, [0, 2, 1, 7, 4, 5, 6, 3], proof77⟩,
  ⟨9, 8, game161, [5, 6, 1, 3, 0, 2, 4, 7], proof161⟩] (by decide +kernel)

def game343 : Targets := [[0, 1, 2], [3, 4, 5], [2, 4, 6], [2, 5, 7], [6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof343 : Guarded game343 := Binary.certify game343 [
  ⟨0, 2, game9, [6, 7, 3, 4, 5], proof9⟩,
  ⟨1, 2, game9, [6, 7, 3, 4, 5], proof9⟩,
  ⟨2, 6, game27, [0, 1, 3, 4, 5, 7], proof27⟩,
  ⟨3, 2, game3, [4, 5, 6, 7], proof3⟩,
  ⟨4, 2, game3, [3, 5, 6, 7], proof3⟩,
  ⟨5, 2, game3, [3, 4, 6, 7], proof3⟩,
  ⟨6, 7, game50, [0, 1, 2, 3, 5, 4], proof50⟩,
  ⟨7, 6, game50, [0, 1, 2, 3, 4, 5], proof50⟩] (by decide +kernel)

def game344 : Targets := [[0, 1, 2], [3, 4], [5, 6, 7], [1, 3, 5, 8], [2, 4, 7, 8], [2, 6, 9], [8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof344 : Guarded game344 := Binary.certify game344 [
  ⟨0, 2, game214, [6, 7, 5, 4, 3, 9, 8, 1], proof214⟩,
  ⟨1, 8, game31, [3, 4, 5, 7, 6, 0, 2, 9], proof31⟩,
  ⟨2, 8, game30, [0, 1, 3, 4, 5, 7, 6, 9], proof30⟩,
  ⟨3, 4, game237, [0, 1, 2, 7, 5, 6, 8, 9], proof237⟩,
  ⟨4, 3, game343, [0, 1, 2, 5, 6, 7, 9, 8], proof343⟩,
  ⟨5, 8, game31, [3, 4, 0, 1, 2, 7, 6, 9], proof31⟩,
  ⟨6, 8, game30, [3, 4, 5, 7, 0, 1, 2, 9], proof30⟩,
  ⟨7, 8, game31, [3, 4, 0, 1, 2, 5, 6, 9], proof31⟩,
  ⟨8, 9, game237, [0, 1, 2, 6, 5, 7, 3, 4], proof237⟩,
  ⟨9, 8, game53, [3, 4, 0, 1, 2, 5, 7, 6], proof53⟩] (by decide +kernel)

def game345 : Targets := [[0, 1], [2, 3], [4, 5], [0, 2, 6, 7], [1, 4, 6, 8], [3, 5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof345 : Guarded game345 := Binary.certify game345 [
  ⟨0, 1, game55, [4, 5, 6, 7, 2, 8, 3], proof55⟩,
  ⟨1, 0, game55, [2, 3, 6, 8, 4, 7, 5], proof55⟩,
  ⟨2, 3, game55, [5, 4, 7, 6, 0, 8, 1], proof55⟩,
  ⟨3, 2, game55, [0, 1, 7, 8, 5, 6, 4], proof55⟩,
  ⟨4, 5, game55, [3, 2, 8, 6, 1, 7, 0], proof55⟩,
  ⟨5, 4, game55, [1, 0, 8, 7, 3, 6, 2], proof55⟩,
  ⟨6, 0, game55, [2, 3, 1, 8, 4, 7, 5], proof55⟩,
  ⟨7, 2, game55, [0, 1, 3, 8, 5, 6, 4], proof55⟩,
  ⟨8, 4, game55, [1, 0, 5, 7, 3, 6, 2], proof55⟩] (by decide +kernel)

def game346 : Targets := [[0, 1], [0, 2, 3, 4], [2, 5, 6, 7], [3, 5, 8], [1, 4, 7, 9], [6, 8, 9], [7, 10], [4, 8, 10]]
set_option maxHeartbeats 5000000 in
theorem proof346 : Guarded game346 := Binary.certify game346 [
  ⟨0, 1, game58, [9, 6, 8, 7, 10, 2, 4, 3, 5], proof58⟩,
  ⟨1, 0, game255, [2, 5, 6, 7, 3, 8, 9, 4, 10], proof255⟩,
  ⟨2, 4, game286, [0, 1, 10, 7, 3, 8, 5, 9, 6], proof286⟩,
  ⟨3, 4, game243, [0, 1, 10, 7, 9, 6, 8, 2, 5], proof243⟩,
  ⟨4, 10, game208, [0, 1, 3, 2, 9, 7, 8, 5, 6], proof208⟩,
  ⟨5, 7, game79, [6, 9, 8, 1, 0, 2, 4, 3, 10], proof79⟩,
  ⟨6, 8, game192, [3, 4, 2, 0, 9, 7, 1, 5, 10], proof192⟩,
  ⟨7, 10, game211, [1, 0, 9, 4, 6, 8, 5, 2, 3], proof211⟩,
  ⟨8, 10, game345, [0, 1, 3, 5, 9, 6, 4, 2, 7], proof345⟩,
  ⟨9, 4, game243, [0, 1, 10, 7, 3, 5, 8, 2, 6], proof243⟩,
  ⟨10, 7, game79, [6, 9, 8, 1, 0, 2, 3, 4, 5], proof79⟩] (by decide +kernel)

def game347 : Targets := [[0, 1], [0, 2, 3], [2, 4, 5], [3, 6, 7], [4, 6, 8], [1, 5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof347 : Guarded game347 := Binary.certify game347 [
  ⟨0, 1, game38, [8, 4, 6, 5, 2, 7, 3], proof38⟩,
  ⟨1, 0, game56, [2, 4, 5, 3, 6, 7, 8], proof56⟩,
  ⟨2, 0, game43, [3, 7, 6, 1, 5, 8, 4], proof43⟩,
  ⟨3, 0, game43, [2, 5, 4, 1, 7, 8, 6], proof43⟩,
  ⟨4, 0, game55, [2, 5, 3, 7, 6, 1, 8], proof55⟩,
  ⟨5, 0, game32, [2, 4, 1, 7, 8, 3, 6], proof32⟩,
  ⟨6, 0, game55, [3, 7, 2, 5, 4, 1, 8], proof55⟩,
  ⟨7, 0, game32, [3, 6, 1, 5, 8, 2, 4], proof32⟩,
  ⟨8, 0, game38, [1, 5, 7, 2, 4, 3, 6], proof38⟩] (by decide +kernel)

def game348 : Targets := [[0, 1], [2, 3], [0, 4, 5], [4, 6, 7], [1, 2, 6, 8], [3, 5, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof348 : Guarded game348 := Binary.certify game348 [
  ⟨0, 1, game55, [2, 3, 6, 7, 4, 8, 5], proof55⟩,
  ⟨1, 0, game43, [4, 7, 6, 5, 3, 8, 2], proof43⟩,
  ⟨2, 3, game38, [7, 4, 6, 5, 0, 8, 1], proof38⟩,
  ⟨3, 2, game32, [1, 0, 6, 7, 4, 8, 5], proof32⟩,
  ⟨4, 0, game309, [1, 8, 2, 6, 5, 3, 7], proof309⟩,
  ⟨5, 0, game43, [4, 6, 7, 1, 2, 8, 3], proof43⟩,
  ⟨6, 0, game55, [4, 7, 1, 8, 2, 5, 3], proof55⟩,
  ⟨7, 0, game55, [4, 6, 5, 8, 3, 1, 2], proof55⟩,
  ⟨8, 0, game38, [4, 6, 7, 1, 2, 5, 3], proof38⟩] (by decide +kernel)

def game349 : Targets := [[0, 1, 2], [0, 3, 4, 5], [2, 5, 8], [3, 6, 7, 8], [1, 6, 9], [4, 7, 9], [8, 10], [5, 9, 10]]
set_option maxHeartbeats 5000000 in
theorem proof349 : Guarded game349 := Binary.certify game349 [
  ⟨0, 5, game155, [10, 8, 2, 1, 4, 7, 9, 3, 6], proof155⟩,
  ⟨1, 5, game243, [0, 2, 10, 8, 4, 7, 9, 3, 6], proof243⟩,
  ⟨2, 5, game155, [10, 8, 0, 1, 4, 7, 9, 3, 6], proof155⟩,
  ⟨3, 5, game197, [0, 2, 1, 10, 8, 4, 9, 7, 6], proof197⟩,
  ⟨4, 5, game170, [0, 2, 1, 10, 8, 3, 7, 6, 9], proof170⟩,
  ⟨5, 10, game347, [2, 8, 0, 1, 4, 3, 9, 6, 7], proof347⟩,
  ⟨6, 8, game168, [2, 0, 1, 3, 4, 5, 7, 9, 10], proof168⟩,
  ⟨7, 8, game66, [2, 0, 1, 3, 5, 4, 6, 9, 10], proof66⟩,
  ⟨8, 10, game211, [2, 5, 1, 0, 6, 9, 7, 3, 4], proof211⟩,
  ⟨9, 10, game348, [1, 6, 7, 4, 2, 0, 8, 5, 3], proof348⟩,
  ⟨10, 8, game66, [2, 0, 1, 3, 4, 5, 6, 9, 7], proof66⟩] (by decide +kernel)

def game350 : Targets := [[0, 1, 2], [3, 4, 5], [1, 6, 7], [4, 6, 8], [7, 8], [5, 7, 9], [2, 8, 9]]
set_option maxHeartbeats 5000000 in
theorem proof350 : Guarded game350 := Binary.certify game350 [
  ⟨0, 7, game7, [3, 5, 4, 1, 2, 6, 8, 9], proof7⟩,
  ⟨1, 7, game7, [3, 5, 4, 0, 2, 6, 8, 9], proof7⟩,
  ⟨2, 7, game31, [0, 1, 3, 5, 4, 9, 8, 6], proof31⟩,
  ⟨3, 7, game7, [0, 1, 2, 5, 4, 9, 8, 6], proof7⟩,
  ⟨4, 7, game31, [3, 5, 0, 1, 2, 6, 8, 9], proof31⟩,
  ⟨5, 7, game7, [0, 1, 2, 3, 4, 9, 8, 6], proof7⟩,
  ⟨6, 7, game34, [0, 1, 2, 3, 5, 4, 9, 8], proof34⟩,
  ⟨7, 8, game28, [0, 2, 1, 3, 4, 5, 6, 9], proof28⟩,
  ⟨8, 7, game28, [0, 1, 2, 3, 5, 4, 9, 6], proof28⟩,
  ⟨9, 7, game34, [3, 5, 4, 0, 1, 2, 6, 8], proof34⟩] (by decide +kernel)

def game351 : Targets := [[0, 1, 2, 3], [1, 5], [4, 5, 6, 7], [2, 6, 8], [3, 7, 8]]
set_option maxHeartbeats 5000000 in
theorem proof351 : Guarded game351 := Binary.certify game351 [
  ⟨0, 1, game42, [4, 5, 6, 7, 2, 8, 3], proof42⟩,
  ⟨1, 5, game21, [0, 2, 3, 6, 8, 7], proof21⟩,
  ⟨2, 1, game24, [4, 5, 7, 6, 3, 8], proof24⟩,
  ⟨3, 1, game24, [4, 5, 6, 7, 2, 8], proof24⟩,
  ⟨4, 1, game21, [2, 6, 8, 5, 7, 3], proof21⟩,
  ⟨5, 1, game21, [2, 6, 8, 4, 7, 3], proof21⟩,
  ⟨6, 1, game6, [4, 5, 7, 2, 8, 3], proof6⟩,
  ⟨7, 1, game6, [4, 5, 6, 3, 8, 2], proof6⟩,
  ⟨8, 1, game23, [4, 5, 6, 7, 2, 3], proof23⟩] (by decide +kernel)

end Cube5.Pattern

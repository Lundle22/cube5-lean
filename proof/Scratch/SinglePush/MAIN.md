# The defense with X at the center

The cell number is x + 5y + 25z. X holds the center 62 and five other cells. O holds 0, 24, 33, 91 and 104. This note concerns this intermediate position. The proof connecting it to the initial game is separate.

## Counting the cases

There are 119 available cells for the five extra X marks. Of the 109 lines, 78 miss all five O marks. Nine of those pass through the center. A threat means four X marks in a live line with one vacancy. Two distinct live lines share at most one cell. If they both pass through the center, their other cells are disjoint. In every case putting at least four X marks on both would need at least six extra marks. This rules out simultaneous threats and makes the counts additive.

| Status at the sixth X move | Positions | Symmetry classes |
| --- | ---: | ---: |
| X already won | 1,104 | 134 |
| Threat in a line through 62 | 235,980 | 20,581 |
| Threat in another line | 39,330 | 3,475 |
| No win or immediate threat | 182,360,859 | 15,243,784 |
| Total | 182,637,273 | 15,267,974 |

The standard library script `countMain.py` reconstructs the 109 lines and the twelve coordinate maps preserving these O marks. It checks the group and computes the counts by Burnside's lemma. A fixed set is a union of cycles. A fixed threatening set must preserve its unique threatening line, so the count separates into choices inside and outside that line.

## Forced blocks outside the center

`Cube5.SPushMainForcedOff` supplies `Cube5.MainForcedOff.case0` through `case40`. Each theorem concerns a representative line and the hole that O must block. X can have any legal extra mark outside that line and the center. The proof checks a response for every additional X move too. Treating those two marks as an unordered pair gives 6,441 pairs per representative, or 264,081 checks before any further symmetry reduction. The proof uses 8,452 layouts and 11,411 distinct local certificates. The lemma `Cube5.MainForcedOff.allPairs` in `Cube5.SPushMFCore` turns the checked pair masks into the stated defense.

## Quiet positions

Each candidate layout fixes the next O mark and covers the surviving lines with disjoint local defenses. Some cells serve a single line. Such a cell can move to another free cell on its line without changing that local defense. Unused cells provide replacements, and a directed acyclic graph lets one replacement release a further cell. Assign a separate binary coordinate to each initial spare. Movable cells inherit a label from one parent or the XOR of two parent labels. When the five extra X marks have independent labels, the verified matching argument supplies distinct replacements for all five at once.

The search first estimated useful placements with fractional linear programming. It then combined local defenses, matched movable cells and ordinary pairs by augmenting paths, and reused layouts across different positions. Later passes exchanged local defenses in successful layouts and retested them on the uncovered positions. The solver output is a source of candidates. The Lean theorems verify the proposed moves and coverage.

| Cumulative search through | Additional layouts | Remaining symmetry classes |
| --- | ---: | ---: |
| quietBank | 19,198 | 880,408 |
| quietAdd | 6,598 | 429,279 |
| quietAnchor | 5,881 | 221,088 |
| quietPatch | 5,455 | 65,178 |
| quietHot | 4,673 | 40,969 |
| quietSwap | 4,714 | 2,829 |
| quietExtend | 424 | 630 |
| quietChain | 110 | 195 |

Those eight search batches contain 47,053 layouts before selection for the main proof. The final 195 classes represent 1,920 positions. There are 131 classes of size twelve, 52 of size six and twelve of size three.

## Individual residual proofs

`Cube5.SPushMFResidual` exports 100 theorems. The file `tail.json` lists the index in `quietChain_reps.bin`, the six X cells ending in 62, the import module and the theorem name. The assertion for each row is `Delay.Answer (On xs) (On [0,24,33,91,104])`.

* A final exchange search found 23 layouts covering 75 classes. A separate search added three. For these 78 cases, the matching was performed before proof generation. The kernel checks the resulting concrete disjoint defenses using `NetStamp.submit` with an empty extra list.
* In the other 22 cases O plays a fixed sixth move. The proof allows every legal seventh X move. There are 360 candidate responses across these cases, each often covering many X moves. `NetStamp.Single.fastCertify` certifies each response mask, then `Single.safe` checks that their union includes every free cell.
* The companion module `Cube5.CenterPushChainCases` supplies 167 answers, 72 in common with this module. Their union covers the 195 classes. The generated `AuditResiduals.lean` checks all 267 exact statements as one conjunction. It reports only the standard Lean dependencies `propext`, `Classical.choice` and `Quot.sound`. A second scan finds no project axiom declarations in these imports.

## Checking the sources

Use Lean 4.19.0 from the project Lean folder and set LEAN_PATH to that folder. The files in Cube5 contain all certificates needed for kernel checking. The search scripts and binary candidate files are unnecessary for a Lean rebuild. The standard library helper `verifySingle.py` accepts `--all --entry Cube5.SPushMainForcedOff` or `--all --entry Cube5.SPushMFResidual` to rebuild a module and its imports. With the residual modules already built, run `lean -j1 Scratch/SinglePush/AuditResiduals.lean` to cross-check both lists.


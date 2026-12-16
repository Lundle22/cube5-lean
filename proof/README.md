# A draw after every opening in 5 × 5 × 5 tic-tac-toe

**With perfect play, the game is a draw. All 125 opening moves have that value.**

Two players alternate marking any empty cell of a 5 × 5 × 5 cube. There is no gravity. The first player to occupy five cells in a straight line wins immediately. A full board with no winner is a draw.

The central theorem is [`Cube5.Solved.result`](Cube5/Solved.lean). Its statement takes no strategy assumptions. The two most useful consequences are

* `Cube5.Solved.draw` proves that after each possible first mark, neither player has a strategy that guarantees a win.
* `Cube5.Solved.play` proves there is a rule that avoids losing for either player. If both players follow it after any first mark, the game lasts exactly 125 moves. Every cell occurs once and neither player wins at any prefix.

A mistake can still lose the game. The proof gives the value of the initial game and every single-mark opening. It does not classify all later positions. The rule uses classical choice. This package establishes its existence and includes the checked defensive plans. It does not provide an interactive player.

## Check the result

Use Lean 4.19.0 and Python 3.10 or later. The Lean version is pinned in `lean-toolchain`. The package has no Mathlib or third-party package dependencies. Extract the ZIP to a short path and run these commands from that folder.

```text
python -B verify.py --inspect
python -B verify.py --workers 2 --jobs 1
```

The first command checks the manifest and import graph. Only the second runs the full proof. It compiles each dependency in topological order into a new temporary directory, then runs [Audit.lean](Audit.lean). That file checks the statements and collects the axioms used by the result and every public Cube5 theorem. It rejects project axioms and any dependencies beyond `propext`, `Classical.choice`, and `Quot.sound`.

This is a large build. The archived proof has 9,603 Lean sources on the main import path including its root and audit. Allow many hours, at least 15 GB of free disk space, and ample memory. Some imports load several gigabytes per Lean process. Start with one worker if memory is limited. To keep built objects between runs, add `--resume` from the first invocation. Use the default fresh mode for independent verification. `VERIFICATION.txt` records the checks performed on the original build.

## Where to look in the proof

**The exact game.** [Geometry](Cube5/Geometry.lean) numbers cells by `x + 5*y + 25*z`, with each coordinate from 0 to 4. The center is 62. The 109 lines consist of 75 parallel to a coordinate axis, 30 face diagonals across the 15 coordinate slices, and four space diagonals. [Lattice](Cube5/Lattice.lean) checks that the cell numbering is a bijection and that the winning predicate is equivalent to owning five successive points with any fixed nonzero integer displacement. [Game](Cube5/Game.lean), [Strategy](Cube5/Strategy.lean), and [Root](Cube5/Root.lean) define legal moves, survival, forced wins, and draws. [PlayToDraw](Cube5/PlayToDraw.lean) connects survival to a single rule for legal histories.

**Why a defense settles the game.** If X opens away from the center, O takes the center. If X opens in the center, O takes a corner. The two replies lead to positions from which O can prevent X from winning. This also gives X a way to prevent O from winning after any opening. X can use the defensive strategy while treating the opening X as a spare friendly mark. Whenever a planned reply is already occupied by X, X can choose any other free cell and retain all the marks required by the simulated defense. [OutsideVerified](Cube5/OutsideVerified.lean) and [CenterOnly](Cube5/CenterOnly.lean) supply the two branches. The final file supplies all arguments required by the older conditional lemmas.

**How the large families are checked.** In [NormalSeatsAll](Cube5/NormalSeatsAll.lean), 742 representative starting positions account for 86,814 fifth-move continuations. In the other main branch O has cells 0, 24, 33, 91, 104. X has the center and five more cells. [MainForcedChecked](Cube5/MainForcedChecked.lean) handles immediate threats. The separate counting script in `Scratch/SinglePush/countMain.py` finds 182,360,859 quiet positions. This count is useful for scale. Lean proves coverage directly.

[QuietColors](Cube5/QuietColors.lean) assigns two colors to cells. At least three of the five extra marks must share one color. Rank the cells, choose three of that color, then use symmetries that preserve the five O marks. There are 5,963 representative triples in the checked tables. For each triple the other two marks can vary. A bit in a matrix represents a choice of the last two cells.

The defensive plans give local tactics for groups of live lines. Some cells have alternatives, so different positions can reuse the same plan. [Network](Cube5/Network.lean) and [NetworkMatch](Cube5/NetworkMatch.lean) connect binary labels on the cells to disjoint assignments of those alternatives. [NetStampSweep](Cube5/NetStampSweep.lean) uses elimination over the two-element field to check many pairs simultaneously. [QuietCollect](Cube5/QuietCollect.lean) moves the answers back by board symmetries. The 71 QuietBand and QuietPass modules in each series check the pair matrices, immediate threats, and remaining exceptions. [QuietLast](Cube5/QuietLast.lean) uses individual replies for the last 195 symmetry classes. [QuietComplete](Cube5/QuietComplete.lean) combines all of them.

The search software helped find the plans. All data needed by the kernel are in the Lean sources. The optional branch notes, scripts, and indexes in `Scratch` explain where the final certificates came from. The build does not run the search or rely on its numerical reports.


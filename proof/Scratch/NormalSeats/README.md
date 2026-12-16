# Normal interruptions

The Lean entry point is `Cube5.NormalSeatsAll`. Its theorem `Cube5.NormalSeats.seats` supplies every entry of `NormalDirect.Jobs.seats`. It concerns one branch of the center opening.

A normal seat has X at 91, 62, x, y and O at 33, 104, 24, 0. The starting condition is the exact `CenterPushN.chosen` table. There are 742 seats with 117 legal fifth X moves each.

## How the certificates work

A plan fixes an O reply and protects every live line with disjoint guarded sets. Fitting the sets around the X marks is a matching problem. A wiring describes which alternative cells each slot can use. Each cell also has a column of bits. For a tuple of extra X marks, `NormalSeats.columns` tests whether every assignment to those marks appears in the columns. The proof in `NormalSeatsCore` turns a successful test into independence and applies the existing matching theorem. Every check uses ordinary kernel reduction.

The Rust search was free to miss positions or choose poor layouts. Only the actual checked layouts and their coverage matter for the final theorem. Low-savings templates were useful for the hardest cases. All of them were already members of the Lean catalog.

| Level | X5 orbits | X5 moves across all seats | Certified plans |
|---|---:|---:|---:|
| Direct O5 answer, groups D through I | 38,374 | 82,038 | 4,975 |
| O5 at 120, then a checked reply to each X6, groups Q, R and S | 2,291 | 4,579 | 6,645 |
| X took 120, rotated O5 at 20, group U | 69 | 165 | 704 |
| X forced an O5 block, group V | 16 | 32 | 311 |
| Total | 40,750 | 86,814 | 12,635 |

The numbers count transposed boards using six symmetries that preserve the starting position. A simultaneous permutation of the X marks leaves the set of marked cells unchanged. In each two-turn case O5 is chosen before quantifying over X6. After the 115 legal X6 choices, O6 may depend on that move.

## Verification

Use the Lean 4.19.0 toolchain and the project's dependency build procedure. Import `Cube5.NormalSeatsAll` and run `#print axioms Cube5.NormalSeats.seats`. No search program, raw position data, or compiled intermediate is needed to check the Lean source.

The kernel checks the following three steps.

1. `exactList` is the private coverage lemma in `Cube5.NormalSeatsTargets`. It checks that the rows contain every input in the original opening table.
2. `Cube5.NormalSeats.verified` associates an unconditional defense with every entry of those rows. Each entry calls the original game theorem after checking the bit mask of successful replies against the entire legal board.
3. `Cube5.NormalSeats.conclude` combines both statements to give `Cube5.NormalSeats.seats`.

Run `python -B Scratch/NormalSeats/sourceAudit.py` from the Lean directory to list this branch’s source dependencies and file checksums in `Scratch/NormalSeats/sources.tsv`. The script is optional.


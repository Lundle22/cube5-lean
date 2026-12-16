# Pressure replies for the center opening

`Cube5.CenterPushChainCases` contains 167 unconditional theorems about ordinary no-gravity cube positions. All 167 have the form `Delay.Answer (On [x₁,x₂,x₃,x₄,x₅,62]) (On [0,24,33,91,104])`. The five extra X points are listed in increasing order. `ChainIndex.json` records each zero-based position number in `quietChain_reps.bin`, its five points, the module and the theorem name. These are individual replies. The outer game proof establishes which replies it needs.

O first places the middle point of one of the face diagonals whose endpoints O already owns. Two holes remain. In every assignment of one hole to X and the other to O, a checked collection of disjoint local defenses prevents X from completing a line. Theorem `Threat.both_sides` applies the earlier threatened-pair argument, which also covers interruptions by X elsewhere. No restriction on X's next move is imposed. The more general `Threat.one_sided` permits a different response to one endpoint under an extra condition. All 167 selected certificates use `both_sides`.

The checker in `CenterPushOnceNet` verifies placements, disjointness, movement of reserved points and full line coverage using Lean. Its conclusion includes `Threat.Standing` at the specified O move. This is needed to apply the threatened-pair rule. `CenterPushOnceView` transports each endpoint defense through a line-preserving symmetry. Each plan's kernel calculation verifies both the tactical orientation and independence of the deleted X cells. The offline search is outside the proof.

After compiling `Cube5.CenterPushChainCases` and its imports, run the following from the Lean project root with its directory on `LEAN_PATH`.

```
lean -j1 Scratch/CenterPush/AuditChain.lean
```

This checks every literal position against its theorem and prints the theorem's dependencies. The December 16 run printed 167 reports, all listing only `propext`, `Classical.choice` and `Quot.sound`. All required certificate data are in the Lean modules. No binary search output is required.

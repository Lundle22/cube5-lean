# A draw after every opening in 5 × 5 × 5 tic-tac-toe

**Project by [Lundle22](https://github.com/Lundle22) · December 16, 2026 · Lean 4.19.0**

X and O take turns marking any empty cell. There is no gravity. The first player to make a straight line of five wins immediately. On this board there are 125 cells and 109 winning lines.

[The formal theorem](proof/Cube5/Solved.lean) says that after **every** opening move, neither player can force a win. The proof also gives a nonlosing rule for either player. If both use it after the opening, all 125 cells fill without a winner. This is an existence proof using classical choice. It does not provide an executable bot or solve every later position.

## Read the proof

- [The proof guide](proof/README.md) explains how the defenses cover families of positions.
- [Board geometry](proof/Cube5/Lattice.lean) verifies the line enumeration against straight paths in integer coordinates.
- [Game rules](proof/Cube5/Game.lean), [forced wins](proof/Cube5/Strategy.lean), [opening values](proof/Cube5/Root.lean), and [legal play](proof/Cube5/PlayToDraw.lean) define what the outcome means.
- [The audit](proof/Audit.lean) checks the theorem statements and all public Cube5 theorem dependencies. The [original incremental run](proof/VERIFICATION.txt) found only `propext`, `Classical.choice`, and `Quot.sound`.
- [Fresh builds on GitHub](https://github.com/Lundle22/cube5-lean/actions/workflows/split.yml) check the published sources in parallel and run the original audit.

## Reproduce the check

Install Lean 4.19.0 and Python 3.10 or newer. From a clone of this repository, run

```sh
cd proof
python -B verify.py --workers 2 --jobs 1
```

The script checks the manifest, builds 9,603 Lean source files in dependency order with an empty build directory, then runs the audit. Allow many hours and at least 15 GB of free disk. Use one worker on a machine with limited memory. For a quick file-integrity check alone, use `python -B verify.py --inspect`.

## Publication record

GitHub published [release v1.0.0](https://github.com/Lundle22/cube5-lean/releases/tag/v1.0.0) on December 16, 2026 at 12:10:25 UTC. [An independently signed timestamp](receipt/README.md) covers the account name, source commit, and exact archive hash.

After [two](https://github.com/Lundle22/cube5-lean/actions/runs/49793393076) [interruptions](https://github.com/Lundle22/cube5-lean/actions/runs/49866254327), the [parallel workflow](.github/workflows/split.yml) checks the same proof tree against the ZIP and divides the work among eight clean machines. Two jobs build 1,437 shared modules with a checkpoint after 1,062 files. Five jobs build independent groups. The last checks the hashes of all 9,115 inputs from those jobs, then finishes the remaining 488 files with the original verifier, including the theorem and audit. This workflow uses no compiled files from previous runs.

**Result:** [run 49879716187](https://github.com/Lundle22/cube5-lean/actions/runs/49879716187) passed on December 16, 2026 at 22:30:41 UTC. It matched all 9,623 files to the v1.0.0 ZIP, built all 9,603 Lean files on Linux, and printed `PASS. Lean accepted the unconditional result and the axiom audit.` Its audit output is identical to [the original record](proof/VERIFICATION.txt): 724,713 Cube5 theorem declarations checked, only `propext`, `Classical.choice`, and `Quot.sound`.

The [original checksum commit](https://github.com/Lundle22/cube5-lean/commit/97306df395400742b587c6442ae5a48669422564) records the exact archive. The [v1.0.0 release](https://github.com/Lundle22/cube5-lean/releases/tag/v1.0.0) includes that archive and its checksum. The files under `proof/` are its extracted contents. GitHub's automatically generated source downloads package this whole repository and have different hashes.

```text
16e07a62fd74977f8d011714cbf25fe5d6bc5ed96c06ec86a371c751920b8279  Cube5-Lean-Solved.zip
```

This is an AI-assisted, computer-checked proof. The project used Codex for proof development, search, and verification. The Lean sources contain the proof data. Rebuilding requires no AI service. The public record dates this release. Priority and external peer review are separate questions.

## Background

József Beck asks about the value of this game in [Combinatorial Games, Open Problem 3.2](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=70). [Cain, Raymond and Källersjö, §6.2](https://arxiv.org/pdf/2509.21494#page=19) describe earlier computational evidence about the five-cell cube.

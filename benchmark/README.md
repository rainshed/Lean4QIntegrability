# Benchmark

English | [中文](README.zh.md)

The benchmark measures how well a prover, a person or an AI, proves the generated propositions of this repository from the definitions alone. It is built from the repository and grows with it: every proposition that gains a verification record becomes a problem.

The benchmark is an output of the project, like the [results overview](https://rainshed.github.io/Lean4QIntegrability/). Nothing in the repository reads it, contributors do nothing for it, and no check of a pull request depends on it. Whether a solution counts as a proof is decided by the same [verifier](../verifier/check.py) that verifies contributed proofs.

## A problem

A problem is one generated proposition that has a verification record. Its file states a theorem named `submission` and proves it with `sorry`.

```lean
import Lean4QIntegrability.Tasks.Specializations.XXZ
open Lean4QIntegrability
theorem submission : Tasks.Specializations.XXZ.periodic.xx_to_XXZ_zeroField := by sorry
```

A solution is one Lean file that proves the same `submission`. It may state and prove any lemmas of its own. The only axioms it may use are `propext`, `Quot.sound` and `Classical.choice`.

| `kind` | What the proposition says |
| --- | --- |
| `claim` | A model, on one boundary and one subdomain, satisfies a criterion, fails it, or is outside its scope |
| `implies`, `excludes`, `covers` | A relation between criteria |
| `specialization` | A subdomain of a model is a special case of another subdomain, of the same model or of another |

## The environment

All problems are solved in one environment, a Lake package that the build script writes.

| Content | In the environment |
| --- | --- |
| mathlib | Yes |
| The modules that the propositions import, from `Core/`, `Models/`, `Criteria/` and `Tasks/` | Yes |
| The proofs under `Results/` | No |
| The lemmas under `Knowledge/` | No |
| `catalog/` and `tasks/registry/`, where the argument of a result is written out | No |

Every problem is therefore proved from the definitions, and no problem can borrow the proof of another. The build fails if a proposition comes to import a module of `Results/` or `Knowledge/`.

## Building

```sh
python3 benchmark/build.py --output OUT
cd OUT/environment
lake exe cache get
lake build
```

`OUT/environment` is the environment. `OUT/problems.json` lists the problems, and records the commit, the toolchain and the modules of the environment.

| Field of a problem | Meaning |
| --- | --- |
| `id` | The name of the target, as in `catalog/results/` |
| `kind`, and the fields from `model` to `criteria` | What the proposition is about, as the generator lists it |
| `module`, `statement` | The Lean module and the constant that state the proposition |
| `file` | The file of the problem in the environment |
| `statement_sha256` | One hash of the statement and of every source of this package that it is read from. When it changes, the problem is a new version of itself, and a result on the old version does not carry over |
| `first_verified` | The day the verification record was merged. It is `null` in a checkout whose history is cut |
| `follows_from` | Present when the generator composed the reference proof from two other targets. The problem is still stated and judged on its own |
| `reference_lines` | The lines of this package that the reference proof reads and the environment lacks. Whole files are counted, so this is an upper bound, and only a rough guide to difficulty |

## Judging

```sh
python3 benchmark/judge.py TARGET SOLUTION.lean --environment OUT/environment
```

The judge compiles the solution in the environment and exports it. It then runs `verifier/check.py TARGET --submission-export` in this repository, which compares the export with the proposition that the verifier generates itself, checks the axioms and replays the proof with `leanchecker`. The verdict is printed as JSON: `verified`, or `rejected` with the stage that failed (`compile`, `export` or `verify`) and the end of the tool's output. The exit status is 0 for `verified`, 1 for `rejected`, and 2 when the solution could not be judged.

- The verifier builds the proposition in this repository, so the repository needs its own `lake exe cache get`.
- Judge in an environment that the prover has not written to. A solution to a changed definition is rejected either way, because the verifier does not read the proposition from the environment.
- Compiling a Lean file runs the code it holds. Judge a solution you do not trust in a sandbox.

## Reporting a score

The benchmark fixes the problems and the judge. It does not fix how the prover works: a single attempt, several rounds with the compiler's output, and an agent with a shell are all possible. Report them with the score, together with the commit in `problems.json`, the limits on tokens and time, and whether the prover had network access.

- The reference proofs are public in this repository. A model trained after a proof was merged may have seen it. Count only the problems whose `first_verified` is later than the training cutoff of the model, and say which day you used.
- The problems are not independent. Several subdomains share one argument, and `follows_from` marks a problem that follows from two others. Report the solved share by `kind` and by bands of `reference_lines`, not as one number alone.

Scores, logs and leaderboards are not kept in this repository.

After each merge, CI builds the list and the environment and checks that every problem file compiles. This job is not required for merging.

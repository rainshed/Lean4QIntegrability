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

A solution is a file `Submission.lean` that proves the same `submission`. It may come with modules of its own under `Submission/`, imported as `Submission.<Name>`. The only axioms it may use are `propext`, `Quot.sound` and `Classical.choice`.

| `kind` | What the proposition says |
| --- | --- |
| `claim` | A model, on one boundary and one subdomain, satisfies a criterion, fails it, or is outside its scope |
| `implies`, `excludes`, `covers` | A relation between criteria |
| `specialization` | A subdomain of a model is a special case of another subdomain, of the same model or of another |

## Rules

- **No network access.** A prover works offline. An agent may not search the web, fetch a page or clone a repository: the reference proofs are public in this repository. A harness that must call the API of its model may reach that API and nothing else.
- **One attempt.** A trial is one run of the prover on one problem. Several trials of a problem are reported as their mean, never as the best of them.
- **The definitions alone.** The prover gets the environment described below and nothing else of this repository.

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
| `reference_lines` | The length of the problem: the lines of this package that the reference proof reads and the environment lacks. Whole files are counted, so this is an upper bound, and only a rough guide to difficulty |

## Running a prover

```sh
python3 benchmark/run.py --prover ./my_agent.sh --network model-api --smoke \
    --environment OUT/environment --output runs/my-run
```

The prover is a command. It is started once for each trial of each problem, in a fresh workspace that holds the statements and a file `Submission.lean` with the problem. It proves `submission` there and exits. Its exit status is not read.

| The prover gets | Content |
| --- | --- |
| `BENCHMARK_PROBLEM` | The id of the problem |
| `BENCHMARK_TRIAL` | The number of the trial, from 1 |
| `BENCHMARK_TIME_LIMIT` | The seconds it has. It is killed when they are over, and what it has written by then is judged |

| The prover may write | Content |
| --- | --- |
| `Submission.lean`, `Submission/**.lean` | The solution. Nothing else in the workspace is judged |
| `usage.json` | Any of `model`, `input_tokens`, `output_tokens`, `cache_read_tokens`, `cache_write_tokens`, `reasoning_tokens` and `cost_usd`. Input tokens exclude both cache counts, and reasoning tokens are a part of the output tokens |
| `logs/` | Anything worth keeping, such as the transcript of the agent |

`--network` is required and says how the prover is kept off the network.

| `--network` | Meaning |
| --- | --- |
| `none` | The prover's process has no network access. The script runs it in a sandbox that enforces this |
| `model-api` | The harness reaches the API of its model and nothing else. The script cannot check this: it is the word of whoever runs it |

The standard time limit is 3600 seconds for a problem. `--time-limit` changes it, and the run then says that its limit is not the standard one. `--trials` tries each problem several times and `--jobs` runs several provers at once. A run that was interrupted continues when it is started again with the same arguments.

### Choosing problems

| Option | Problems |
| --- | --- |
| `--smoke` | The shortest problem of each type, to check that a prover is wired up. A type whose shortest problem is longer than 1000 lines has none |
| `--min-lines`, `--max-lines` | The problems whose `reference_lines` lie in this range |
| `--ids`, `--ids-file` | These problems |
| None of them | All problems |

There are no difficulty bands. The length is the only measure the benchmark has, and it is a rough one.

## What a run records

A run is a directory.

| File | Content |
| --- | --- |
| `run.json` | The commit of the benchmark and whether the repository had uncommitted changes, the chosen problems, the time limit and the number of trials, the prover's command, model and harness, the network setting, the machine |
| `results.jsonl` | One record for each trial of each problem |
| `summary.json` | The totals |
| `solutions/<id>/<trial>/` | The solution |
| `logs/<id>/<trial>/` | The prover's output, its `usage.json` and `logs/`, and the verdict of the judge |

| Field of a record | Meaning | From |
| --- | --- | --- |
| `outcome` | `solved`, `unsolved` or `error` | The verifier |
| `stage`, `reason` | Where an unsolved trial stopped: `no_submission`, `timeout`, `compile`, `export` or `verify` | The judge |
| `seconds`, `timed_out` | The wall-clock time from the start of the prover to its exit | Measured by the script |
| `phases` | When the prover and the judge started and finished | Measured by the script |
| `tokens`, `cost_usd`, `model` | What `usage.json` said. A value that was not reported is `null`, not 0 | Reported by the prover |

A solved trial counts 1 and an unsolved one 0. An `error` is a trial that failed outside the prover, for instance because the prover did not start or the judge could not run. It counts neither way and is run again when the run is continued.

The summary gives the share of solved trials, the total time and the median time on solved problems, and the same two numbers for tokens. Time and tokens stand beside the share and are never folded into it.

```sh
python3 benchmark/score.py runs/my-run
python3 benchmark/score.py runs/my-run --since 2027-01-01
```

`--since` counts only the problems first verified from that day on.

## Judging

```sh
python3 benchmark/judge.py TARGET SOLUTION --environment OUT/environment
```

`SOLUTION` is a directory with `Submission.lean`, or one Lean file. The judge writes a workspace of its own from the environment, puts only `Submission.lean` and the Lean files under `Submission/` into it, and builds and exports them there. It then runs `verifier/check.py TARGET --submission-export` in this repository, which compares the export with the proposition that the verifier generates itself, checks the axioms and replays the proof with `leanchecker`. The exit status is 0 for `verified`, 1 for `rejected`, and 2 when the solution could not be judged.

- Compiling a Lean file runs the code it holds. The judge compiles a solution in a sandbox that has no network access and can write only to the judge's temporary directory: `sandbox-exec` on macOS, `bwrap` on Linux. Without a working sandbox it refuses, unless `--no-sandbox` is given. The Linux sandbox has not been tested yet.
- Nothing a prover did to its workspace reaches the judgment, and a solution to a changed definition is rejected, because the verifier does not read the proposition from the environment.
- The verifier builds the proposition in this repository, so the repository needs its own `lake exe cache get`.

### Solutions made elsewhere

A harness that cannot be wrapped as a local command writes its solutions to `runs/my-run/solutions/<id>/<trial>/`, and optionally a `usage.json` to `runs/my-run/logs/<id>/<trial>/`, which may also hold `seconds`. The time is then reported by the harness, and the records say so.

```sh
python3 benchmark/score.py runs/my-run --judge --environment OUT/environment \
    --network model-api --model MODEL --harness HARNESS
```

### Checking a run

A run holds its solutions, so anyone can judge them again.

```sh
python3 benchmark/score.py runs/my-run --rejudge --environment OUT/environment
```

## Reporting a score

Report the share of solved trials together with what `run.json` holds: the commit, the chosen problems, the time limit, the number of trials, the model, the harness and the network setting. Two scores compare only when all of these agree. Publish the run directory with the score.

- The reference proofs are public in this repository. A model trained after a proof was merged may have seen it. Count only the problems whose `first_verified` is later than the training cutoff of the model, with `--since`, and say which day you used.
- The problems are not independent. Several subdomains share one argument, and `follows_from` marks a problem that follows from two others. A score on few problems is uncertain, and more so than their number suggests.

Scores, logs and leaderboards are not kept in this repository.

## Limitations

- The reference proofs are public, so a score on problems older than a model's training cutoff says little.
- `reference_lines` bounds the reference proof from above and is not a measured difficulty. No model has been run on the benchmark yet, so the standard time limit is provisional.
- Tokens and cost are reported by the prover. Time depends on the machine and on the speed of the model's API.
- `--network model-api` is declared, not enforced.
- Every problem file and `problems.json` carry a canary string that asks for the benchmark to be kept out of training data. It is a request and enforces nothing.

If the statement of a problem does not say what the model or the criterion means, report it as described under “Reviews and issue reports” in the [contributing guide](../CONTRIBUTING.md#reviews-and-issue-reports). A corrected definition changes `statement_sha256`, and the problem becomes a new version of itself.

After each merge, CI builds the list and the environment and checks that every problem file compiles. This job is not required for merging.

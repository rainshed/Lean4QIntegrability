# Benchmark

[English](README.md) | 中文

本 benchmark 衡量证明者（人或 AI）只凭定义证明本仓库生成的命题的能力。它由仓库生成，并随仓库增长：每条命题有了验收记录，就成为一道题目。

benchmark 是项目的一项产出，与[结果总览](https://rainshed.github.io/Lean4QIntegrability/)并列。仓库里没有任何东西读取它，贡献者不需要为它做任何事，PR 的检查也都不依赖它。一份解答算不算证明，由验收贡献证明的同一个[验证器](../verifier/check.py)判定。

## 一道题目

一道题目是一条已有验收记录的生成命题。题目文件陈述名为 `submission` 的定理，并用 `sorry` 证明它。

```lean
import Lean4QIntegrability.Tasks.Specializations.XXZ
open Lean4QIntegrability
theorem submission : Tasks.Specializations.XXZ.periodic.xx_to_XXZ_zeroField := by sorry
```

解答是一份证明同一个 `submission` 的文件 `Submission.lean`。它可以带有放在 `Submission/` 下的自用模块，以 `Submission.<Name>` 导入。它只能使用 `propext`、`Quot.sound` 和 `Classical.choice` 三条公理。

| `kind` | 命题说什么 |
| --- | --- |
| `claim` | 一个模型在一种边界和一个子域上满足某条判据、不满足它，或不在它的适用范围内 |
| `implies`、`excludes`、`covers` | 判据之间的一条关系 |
| `specialization` | 一个模型的一个子域是另一个子域的特例，后者属于同一个模型或另一个模型 |

## 规则

- **不联网。** 证明者离线工作。agent 不得搜索网页、抓取页面或克隆仓库：参考证明就公开在本仓库中。必须调用模型 API 的 harness 可以访问该 API，除此之外什么都不能访问。
- **只试一次。** 一次试验是证明者在一道题目上运行一次。同一道题目的多次试验按平均值报告，不取其中最好的一次。
- **只凭定义。** 证明者得到下文所述的环境，除此之外得不到本仓库的任何内容。

## 环境

所有题目在同一个环境中求解。环境是出题脚本写出的一个 Lake 包。

| 内容 | 是否在环境中 |
| --- | --- |
| mathlib | 是 |
| 命题导入的模块，来自 `Core/`、`Models/`、`Criteria/` 和 `Tasks/` | 是 |
| `Results/` 下的证明 | 否 |
| `Knowledge/` 下的引理 | 否 |
| `catalog/` 和 `tasks/registry/`，结果的论证写在其中 | 否 |

因此每道题目都从定义出发证明，任何题目都不能借用另一道题目的证明。若有命题导入了 `Results/` 或 `Knowledge/` 的模块，出题脚本报错。

```sh
python3 benchmark/build.py --output OUT
cd OUT/environment
lake exe cache get
lake build
```

`OUT/environment` 是环境。`OUT/problems.json` 列出全部题目，并记录提交、工具链和环境中的模块。

| 题目的字段 | 含义 |
| --- | --- |
| `id` | 目标名，与 `catalog/results/` 中相同 |
| `kind`，以及从 `model` 到 `criteria` 的各字段 | 命题说的是什么，取自生成器的清单 |
| `module`、`statement` | 陈述命题的 Lean 模块和常量 |
| `file` | 题目文件在环境中的位置 |
| `statement_sha256` | 对命题及其所读到的本包全部源码算出的一个哈希。它变化时，这道题目成为自己的新版本，旧版本上的结果不沿用 |
| `first_verified` | 验收记录合并的日期。在历史被截断的检出中为 `null` |
| `follows_from` | 参考证明由生成器从另外两个目标拼出时才有。这道题目仍然单独陈述、单独判定 |
| `reference_lines` | 题目的长度：参考证明读到而环境中没有的本包代码行数。按整个文件计，所以是上限，只能粗略反映难度 |

## 运行证明者

```sh
python3 benchmark/run.py --prover ./my_agent.sh --network model-api --smoke \
    --environment OUT/environment --output runs/my-run
```

证明者是一条命令。每道题目的每次试验启动它一次，启动时所在的全新工作区里有各条命题和一份写着题目的 `Submission.lean`。它在那里证明 `submission`，然后退出。它的退出状态不被读取。

| 证明者得到 | 内容 |
| --- | --- |
| `BENCHMARK_PROBLEM` | 题目的 id |
| `BENCHMARK_TRIAL` | 试验的序号，从 1 开始 |
| `BENCHMARK_TIME_LIMIT` | 它可用的秒数。时间一到它就被终止，此时已写出的内容照常判定 |

| 证明者可以写 | 内容 |
| --- | --- |
| `Submission.lean`、`Submission/**.lean` | 解答。工作区里的其他内容都不判定 |
| `usage.json` | `model`、`input_tokens`、`output_tokens`、`cache_read_tokens`、`cache_write_tokens`、`reasoning_tokens` 和 `cost_usd` 中的任意几项。输入 token 不含两项缓存计数，推理 token 是输出 token 的一部分 |
| `logs/` | 任何值得保留的东西，例如 agent 的对话记录 |

`--network` 必须给出，它说明证明者怎样被隔离在网络之外。

| `--network` | 含义 |
| --- | --- |
| `none` | 证明者的进程没有网络访问。脚本把它放进沙箱运行，由沙箱保证这一点 |
| `model-api` | harness 访问它的模型的 API，除此之外什么都不访问。脚本无法检查这一点，它是运行者的声明 |

标准时限是每道题目 3600 秒。`--time-limit` 可以改变它，此时这次运行会写明它的时限不是标准时限。`--trials` 把每道题目试若干次，`--jobs` 同时运行若干个证明者。被中断的运行用相同的参数再次启动即可继续。

### 选择题目

| 选项 | 题目 |
| --- | --- |
| `--smoke` | 每种类型中最短的一道，用来检查证明者是否接好。最短的题目仍超过 1000 行的类型不出题 |
| `--min-lines`、`--max-lines` | `reference_lines` 落在这个范围内的题目 |
| `--ids`、`--ids-file` | 指定的题目 |
| 都不给 | 全部题目 |

没有难度分档。长度是 benchmark 唯一的度量，而且是粗略的。

## 一次运行记录什么

一次运行是一个目录。

| 文件 | 内容 |
| --- | --- |
| `run.json` | benchmark 的提交以及仓库当时是否有未提交的改动，所选的题目，时限和试验次数，证明者的命令、模型和 harness，网络设置，机器 |
| `results.jsonl` | 每道题目的每次试验一条记录 |
| `summary.json` | 汇总 |
| `solutions/<id>/<trial>/` | 解答 |
| `logs/<id>/<trial>/` | 证明者的输出、它的 `usage.json` 和 `logs/`，以及裁判脚本的结论 |

| 记录的字段 | 含义 | 来源 |
| --- | --- | --- |
| `outcome` | `solved`、`unsolved` 或 `error` | 验证器 |
| `stage`、`reason` | 未解出的试验停在哪里：`no_submission`、`timeout`、`compile`、`export` 或 `verify` | 裁判脚本 |
| `seconds`、`timed_out` | 从证明者启动到它退出的墙钟时间 | 由脚本测量 |
| `phases` | 证明者和裁判脚本各自的起止时刻 | 由脚本测量 |
| `tokens`、`cost_usd`、`model` | `usage.json` 中所写的内容。没有报告的值是 `null`，不是 0 | 由证明者报告 |

解出的试验计 1，未解出的计 0。`error` 是在证明者之外失败的试验，例如证明者没有启动，或裁判脚本无法运行。它两边都不计，继续运行时会重新运行。

汇总给出解出试验的比例、总用时和解出题目的用时中位数，以及 token 的这两个数。用时和 token 与比例并列，从不折算进比例。

```sh
python3 benchmark/score.py runs/my-run
python3 benchmark/score.py runs/my-run --since 2027-01-01
```

`--since` 只统计从那一天起首次验收的题目。

## 判定

```sh
python3 benchmark/judge.py TARGET SOLUTION --environment OUT/environment
```

`SOLUTION` 是一个含有 `Submission.lean` 的目录，或一份 Lean 文件。裁判脚本由环境写出一个它自己的工作区，只把 `Submission.lean` 和 `Submission/` 下的 Lean 文件放进去，在那里编译并导出。然后它在本仓库中运行 `verifier/check.py TARGET --submission-export`。验证器把导出的证明与它自己生成的命题对照，检查公理，并用 `leanchecker` 重放证明。退出状态 0 表示 `verified`，1 表示 `rejected`，2 表示这份解答无法判定。

- 编译 Lean 文件会运行其中的代码。裁判脚本在沙箱中编译解答，沙箱没有网络访问，并且只能写入裁判脚本的临时目录：macOS 上用 `sandbox-exec`，Linux 上用 `bwrap`。没有可用的沙箱时它拒绝判定，除非给出 `--no-sandbox`。Linux 上的沙箱尚未测试。
- 证明者对它的工作区所做的任何事都不会进入判定。针对被改动的定义写出的解答会被拒绝，因为验证器不从环境读取命题。
- 验证器在本仓库中生成命题，所以仓库自身也要先运行 `lake exe cache get`。

### 在别处做出的解答

无法包装成本地命令的 harness 把解答写到 `runs/my-run/solutions/<id>/<trial>/`，并可以把一份 `usage.json` 写到 `runs/my-run/logs/<id>/<trial>/`，其中还可以有 `seconds`。此时用时由 harness 报告，记录中会写明。

```sh
python3 benchmark/score.py runs/my-run --judge --environment OUT/environment \
    --network model-api --model MODEL --harness HARNESS
```

### 复核一次运行

一次运行保存着它的解答，所以任何人都可以重新判定。

```sh
python3 benchmark/score.py runs/my-run --rejudge --environment OUT/environment
```

## 报告成绩

报告解出试验的比例时，一并给出 `run.json` 中的内容：提交、所选的题目、时限、试验次数、模型、harness 和网络设置。这些全都一致时，两个成绩才可以比较。成绩连同运行目录一起公布。

- 参考证明公开在本仓库中。在某个证明合并之后训练的模型可能见过它。用 `--since` 只统计 `first_verified` 晚于模型训练截止日期的题目，并写明所用的日期。
- 题目之间不独立。若干子域共用同一个论证，`follows_from` 标出由另外两道题目推出的题目。题目数少时成绩不确定，而且比题目数看上去的更不确定。

成绩、日志和榜单不存放在本仓库。

## 局限

- 参考证明是公开的，所以在早于模型训练截止日期的题目上，成绩说明不了多少。
- `reference_lines` 是参考证明的上限，不是测得的难度。还没有任何模型在 benchmark 上运行过，所以标准时限是暂定的。
- token 和花费由证明者报告。用时取决于机器和模型 API 的速度。
- `--network model-api` 是声明，没有强制手段。
- 每个题目文件和 `problems.json` 都带有一个 canary 字符串，请求不要把 benchmark 用于训练数据。它只是请求，没有任何强制力。

如果一道题目的命题没有表达出模型或判据的原意，按[贡献指南](../CONTRIBUTING.zh.md#审核和报错)「审核和报错」一节所述报告。定义修正后 `statement_sha256` 随之变化，这道题目成为自己的新版本。

每次合并后，CI 生成题目清单和环境，并检查每个题目文件都能编译。这项任务不是合并的必需检查。

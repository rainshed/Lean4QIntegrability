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

解答是一份证明同一个 `submission` 的 Lean 文件，其中可以陈述并证明任意自用的引理。它只能使用 `propext`、`Quot.sound` 和 `Classical.choice` 三条公理。

| `kind` | 命题说什么 |
| --- | --- |
| `claim` | 一个模型在一种边界和一个子域上满足某条判据、不满足它，或不在它的适用范围内 |
| `implies`、`excludes`、`covers` | 判据之间的一条关系 |
| `specialization` | 一个模型的一个子域是另一个子域的特例，后者属于同一个模型或另一个模型 |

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

## 生成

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
| `reference_lines` | 参考证明读到而环境中没有的本包代码行数。按整个文件计，所以是上限，只能粗略反映难度 |

## 判定

```sh
python3 benchmark/judge.py TARGET SOLUTION.lean --environment OUT/environment
```

裁判脚本在环境中编译解答并导出，然后在本仓库中运行 `verifier/check.py TARGET --submission-export`。验证器把导出的证明与它自己生成的命题对照，检查公理，并用 `leanchecker` 重放证明。结论以 JSON 输出：`verified`，或 `rejected` 并给出失败的环节（`compile`、`export` 或 `verify`）和工具输出的末尾。退出状态 0 表示 `verified`，1 表示 `rejected`，2 表示这份解答无法判定。

- 验证器在本仓库中生成命题，所以仓库自身也要先运行 `lake exe cache get`。
- 判定时使用证明者没有写入过的环境。针对被改动的定义写出的解答无论如何都会被拒绝，因为验证器不从环境读取命题。
- 编译 Lean 文件会运行其中的代码。不可信的解答请在沙箱中判定。

## 报告成绩

benchmark 规定题目和裁判，不规定证明者怎样工作：单次作答、带编译器输出的多轮作答、带 shell 的 agent 都可以。报告成绩时一并写明工作方式、`problems.json` 中的提交、token 和时间的上限，以及证明者能否联网。

- 参考证明公开在本仓库中。在某个证明合并之后训练的模型可能见过它。只统计 `first_verified` 晚于模型训练截止日期的题目，并写明所用的日期。
- 题目之间不独立。若干子域共用同一个论证，`follows_from` 标出由另外两道题目推出的题目。按 `kind` 和 `reference_lines` 的区间分别报告解出的比例，不要只报一个数。

成绩、日志和榜单不存放在本仓库。

每次合并后，CI 生成题目清单和环境，并检查每个题目文件都能编译。这项任务不是合并的必需检查。

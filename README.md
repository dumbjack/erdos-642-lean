# Erdős Problem #642 — Lean 4 Formalization (JSP-000522)

**Human-directed project · AI-generated Lean proofs**

Hong Haomiao (洪浩淼, [@dumbjack](https://github.com/dumbjack)) selected the problem, defined the criteria for ranking research problems, and organized the multi-agent workflow. He maintains this repository and provided the computing resources and model budget.

AI agents generated the Lean proofs for this formalization of Xiaolin Wang’s disproof. The maintainer relies on the reported mechanical checks. He has not independently reviewed the mathematical argument and does not claim to understand the full proof.

**项目分工**　洪浩淼（Hong Haomiao）负责选题、制定研究优先级标准、组织多智能体协作、提供算力和模型预算，并维护仓库。新增的 Lean 证明由 AI 生成。维护者依据机器核验结果报告进展，未独立审阅数学论证，也不声称理解完整证明。

## Overview / 概述

**Problem (Erdős #642):** Let $f(n)$ be the maximum number of edges in a graph on $n$ vertices in which every cycle has strictly more vertices than chords. Is $f(n) = O(n)$?

**Answer: No (`¬ (f(n) = O(n))`).** We formalize the unbounded-density construction from Section 5 of Xiaolin Wang (*Cycles with many chords: an inverse Ackermann bound*, `arXiv:2612.28629`), establishing that for every $C \in \mathbb{R}$ there exists an admissible finite graph $G$ on $\mathrm{Fin}\, n$ with $|E(G)| > C n$.

**中文简介：** 设 $f(n)$ 为 $n$ 顶点简单图中满足“每个圈的顶点数严格大于弦数”的最大边数。Erdős 猜测 $f(n) = O(n)$。本仓库基于 Xiaolin Wang (`arXiv:2612.28629`) 第 5 节的构造，在 Lean 4.36.0 中给出 $f(n) \neq O(n)$ 的形式化反证，目标声明与 `google-deepmind/formal-conjectures` 的 `FormalConjectures/ErdosProblems/642.lean` 精确对齐。

## Attribution & Provenance / 来源与致谢

- **Mathematical Proof:** Xiaolin Wang, *Cycles with many chords: an inverse Ackermann bound*, `arXiv:2612.28629` (2026), Section 5.
- **Problem Reference:** [erdosproblems.com/642](https://www.erdosproblems.com/642)
- **Formal Statement Alignment:** `Targets.lean` matches the exact definitions and statement from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/642.lean`).
- **Prior Independent Formalization:** An independent Lean 4 disproof of Erdős #642 was previously published at [`shubhamphal/erdos-642`](https://github.com/shubhamphal/erdos-642) (Dec 5, 2026). This repository is an independent formalization specifically of Xiaolin Wang's inverse-Ackermann construction (`arXiv:2612.28629`, Section 5).
- **Formalization:** **AI-generated Lean proofs / AI 生成 Lean 证明**, Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Exact Theorem Statement / 形式化定理陈述

From `Targets.lean`:

```lean
namespace Erdos642

/-- Every cycle of the graph `G` has more vertices than chords. -/
def CyclesHaveMoreVerticesThanChords {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (v : V) (c : G.Walk v v), c.IsCycle → {e : Sym2 V | c.IsChord e}.ncard < c.length

open scoped Classical in
/-- The maximal number `f(n)` of edges of a graph on `n` vertices in which every cycle has more
vertices than chords. -/
noncomputable def maxEdges (n : ℕ) : ℕ :=
  (Finset.univ.filter fun G : SimpleGraph (Fin n) => CyclesHaveMoreVerticesThanChords G).sup
    fun G => G.edgeSet.ncard

/-- Exact disproof target for `FormalConjectures/ErdosProblems/642.lean` (`erdos_642`):
`f(n)` is NOT `O(n)`. -/
def TargetStatement : Prop :=
  ¬ ((fun n : ℕ => (maxEdges n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)))

end Erdos642
```

Main theorem (`Main.lean`):

```lean
Erdos642.erdos_642_disproof : Erdos642.TargetStatement
```

## Module Architecture / 模块结构

| File | Role |
| :--- | :--- |
| `Targets.lean` | Exact `FormalConjectures` definitions (`CyclesHaveMoreVerticesThanChords`, `maxEdges`, `TargetStatement`), `isBigO_iff_uniform_edge_bound`, and `targetStatement_of_unbounded_density` |
| `Erdos642/Sparsity.lean` | `LocallySparse`, `PathCoverSparse`, `HasPathCover`, bridge theorem `cyclesHaveMoreVerticesThanChords_of_sparsity`, and Ackermann-type hierarchy `fastGrow` |
| `Erdos642/RandomMatching.lean` | **Lemma 5.2** (`lemma_5_2`): preserving local sparsity under a random bijection matching with $\le F_0(x)/2$ vertex deletions |
| `Erdos642/PathCoverStep.lean` | **Lemma 5.3** (`lemma_5_3`): parameters (`C_param`, `τ_param`, `η_param`, `K_param`), simple path list decomposition (`splitRuns`, `internalNegRuns`), and sequential path-cover sparsity preservation |
| `Erdos642/Construction.lean` | **Proposition 5.1** (`prop_5_1`) and **`erdos_642_disproof`**: `balanced_coloring`, `distBall_card_le`, `child_dist_gt`, DFS tree rounds, induction on `k`, and disproof assembly |
| `Erdos642.lean` | Root library import file |
| `Main.lean` | Entrypoint checking `Erdos642.erdos_642_disproof : Erdos642.TargetStatement` and printing its axioms |
| `audit.py` | Automated check for forbidden tokens, target match, clean build, standard axioms, and `leanchecker` |
| `reproduce.sh` | One-command clean reproduction script |
| `PROOF.md` | Mathematical & formalization blueprint mapping Section 5 of `arXiv:2612.28629` to Lean modules |

## Verification & Reproduction / 验证与复现

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib commit:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Standard axioms only:** `[propext, Classical.choice, Quot.sound]`
- **Zero placeholders:** No `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, or `native_decide`.

Run locally:

```bash
bash reproduce.sh
```

Or step by step:

```bash
lake exe cache get
lake build
lake env leanchecker --fresh Erdos642
python3 audit.py
```

## License / 许可证

Licensed under the Apache License, Version 2.0. See `LICENSE`.

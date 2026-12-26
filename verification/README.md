# Verification · 机器核验

[Unified P1–P4 audit / 统一核验](audits/unified/PROOF_AUDIT.md) · [复现方式](../docs/research/checkpoints/09-unified.md) · [一般阶反向核对](general_reverse.md)

[English](../README.md) · [中文首页](../README.zh-CN.md) · [Build and audit records](evidence/README.md)

## Theorem axiom audit · 定理级公理审计

After `lake build`, run `lake env python3 verification/check_axioms.py`. The checker keeps the
[104 baseline declarations](Audit.lean), [76 arc and depth declarations](ArcAudit.lean) and separately checks [this branch’s theorems](TheoremAudit.lean)
against the [Comparator list](comparator.json). Open the run summary for the actual transitive axioms.

构建后运行上述命令。基础清单与核心定理分开检查，重合项只计一次。允许的公理为
`propext`、`Classical.choice` 和 `Quot.sound`。漏项、重复、额外公理或清单不一致会使核验失败。
公理审计不判断定理的假设是否忠实对应原论文。

- `HPTBW.AllOp.general_isola`
- `HPTBW.AllOp.sixth_isola`
- `HPTBW.AllOp.fifth_isola`
- `HPTBW.AllOp.sixth_measured`
- `HPTBW.Depth.moving_zero`
- `HPTBW.Depth.moving_neutral`
- `HPTBW.AllOp.exceptional_isola`

Run the [build commands](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/README.md#reproduction) first. All paths below are relative to the repository root. The audit requires Python 3 with its standard library.

```sh
lake env python verification/check_axioms.py
lake env lean -s65536 --run verification/audits/six-steps/evidence/Replay.lean
```

| Scope | What the check establishes |
| --- | --- |
| [Axiom report](evidence/audit.txt) | [The checker](check_axioms.py) compares the declarations requested in [Audit.lean](Audit.lean) with the report and checks their transitive axioms. |
| [Project replay](audits/six-steps/evidence/replay.txt) | [Replay.lean](audits/six-steps/evidence/Replay.lean) replays 1,427 constants from 74 project modules against precompiled external imports. It checks both main declarations. |
| [Dependency trace](audits/six-steps/evidence/Index.md) | The periodic main theorem reaches 962 constants in 64 modules. This narrower count describes one theorem's dependencies. |
| [Entry module](evidence/replay.txt) | `lake env leanchecker --verbose Physical` replays the entry module against its imports. |

The project replay uses the Lean kernel. Replaying Mathlib from scratch and assessing agreement with the published equations are separate tasks. See the [paper comparison](../docs/Alignment.md), [reverse audit](audits/review/PROOF_AUDIT.md) and [six-step review](audits/six-steps/PROOF_AUDIT.md) for the internal reviews and their limitations.

## Inspect the theorem

Save this example as a local Lean file and run `lake env lean` followed by the filename.

```lean
import HPTBW

#print HPTBW.Physical.Stokes
#print HPTBW.Physical.MatrixEigen
#check HPTBW.Physical.any_wavenumber
#check HPTBW.Physical.spectral_pair
#print axioms HPTBW.Physical.any_wavenumber
```

Optional [symbolic checks](evidence/README.md#optional-algebra-check) use SymPy. Lean does not depend on their output.

## GitHub Actions and Comparator

[Lean verification](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap4) builds the Lean targets on GitHub's Ubuntu runner, checks the baseline axiom report, and replays the P4 proof in the Lean kernel.

The job builds a challenge module from [the pinned P4 source](https://github.com/DZHResearch/HPTBW-formalization/blob/46165d8e564e2228c76db4ddffabf120197a6834/HPTBW/ArcMain.lean). CI changes only the import paths of the reference file to match the current module layout. The sandboxed `lake comparator` checks the statements listed in [comparator.json](comparator.json), enforces the axiom allowlist, and replays the solution export in Lean's kernel. The challenge and solution use the checkout's imported definitions.

## Module paths · 模块路径

[Source guide](../HPTBW/README.md) · Existing build transcripts refer to the snapshots that produced them. Use the current workflow for a fresh check. Historical file hashes are specific to their original revisions.

旧日志对应生成时的版本。复核当前源码请使用本分支工作流。核对历史校验值请检出相应旧提交。

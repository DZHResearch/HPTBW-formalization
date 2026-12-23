# Verification · 机器核验

[Unified P1–P4 audit / 统一核验](audits/unified/PROOF_AUDIT.md) · [复现方式](../research/checkpoints/09-unified.md) · [一般阶反向核对](general_reverse.md)

[English](../README.md) · [中文首页](../README.zh-CN.md) · [Build and audit records](evidence/README.md)

Run the [build commands](../README.md#reproduction) first. All paths below are relative to the repository root. The audit requires Python 3 with its standard library.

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
import Physical

#print HPTBW.Physical.Stokes
#print HPTBW.Physical.MatrixEigen
#check HPTBW.Physical.any_wavenumber
#check HPTBW.Physical.spectral_pair
#print axioms HPTBW.Physical.any_wavenumber
```

Optional [symbolic checks](evidence/README.md#optional-algebra-check) use SymPy. Lean does not depend on their output.

## GitHub Actions and Comparator

[Lean verification](https://github.com/daizhouhao/HPTBW-formalization/actions/workflows/lean.yml) builds the project on Linux, checks the axiom report and runs the toolchain's sandboxed `lake comparator`. The homepage badge tracks the workflow on `main`.

The job reads [the frozen periodic file](https://github.com/daizhouhao/HPTBW-formalization/blob/f46a7deb9791dc8356cdfa702db4cd327e941a0d/Physical.lean) from Git history as a separate challenge module. It compares the statements of `any_wavenumber` and `spectral_pair` with the current `Physical` module, checks the [axiom allowlist](../comparator.json) and runs the Lean kernel on the solution export. Both modules use the checkout's imported definitions. The comparison covers these two statements relative to those definitions. The [paper comparison](../docs/Alignment.md) discusses their mathematical interpretation.

To reproduce the [workflow](../.github/workflows/lean.yml) use a disposable full checkout on Linux with Bubblewrap. The last step adds a temporary Lake target in that checkout. The regular project build remains unchanged.

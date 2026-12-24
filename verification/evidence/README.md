# Verification record

[Overview](../../README.md) · [Paper comparison](../../docs/Alignment.md) · [Periodic theorem](../../HPTBW/Physical.lean)

## What was checked

The project contains 72 modules under [HPTBW](../../HPTBW/) and two root modules. The previous distribution provided the 54 modules from `36a5396b9ebd0d60fe98db12138b27fefa15cc71` and [Conjecture](../../HPTBW/Instability/Quadratic/Conjecture.lean). This edition adds 18 modules and [Physical](../../HPTBW/Physical.lean). The build uses Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

| Check | Evidence |
| --- | --- |
| Build | [Selected lines](build.txt) from the second project directory. It started without project objects. The first pass built 72 modules. The second pass built ProductRule and Operator and rebuilt Physical. Both succeeded. The main directory also built successfully. Lake emitted module-system import warnings. |
| Statements and axioms | [Audit input](../Audit.lean) and [full report](audit.txt). A separate Lean process imports Physical, prints definitions and checks transitive axioms. [The checker](../check_axioms.py) requires a report for every named declaration. All 87 passed using only `propext`, `Classical.choice` and `Quot.sound`. Both directories produced byte-identical reports. |
| Project replay | [All 74 project modules](../audits/six-steps/evidence/replay.txt) using the [project replay script](../audits/six-steps/evidence/Replay.lean). |
| Entry module replay | [LeanChecker output](replay.txt) for `Physical` against its imports, with one Lean thread. This uses the same kernel. A fresh replay of the entire Mathlib environment was not performed. |
| Source and packaging | The two build directories agreed byte for byte on the Lean sources, verification scripts, toolchain, Lake file and manifest. The source scan checked for proof placeholders, additional axioms and native shortcuts. [Checksums](../SHA256SUMS) cover every other distributed file. |
| Algebra | [Twelve symbolic checks](sympy.txt) from the earlier distribution. No Lean proof depends on Python output. |

The Windows builds reused the pinned dependencies through Lake's `--packages` option. Machine-specific paths and compiled objects are excluded. The [reproduction commands](https://github.com/DZHResearch/HPTBW-formalization/blob/ae1b7be044185b403acd6c4724f3cbb2fe78c2ec/README.md#reproduction) use the manifest. Downloading the dependencies on a separate machine was not tested.

## Scope

The comparison of the paper's text with Lean definitions is a reading judgment. The equivalences between the formal periodic and coefficient problems are Lean theorems. The [comparison](../../docs/Alignment.md) identifies the hypotheses and the precise scope of the spectral conclusion. A same-family reader checked an earlier periodic statement before the expanded matrix and product-rule modules were added. This was an internal reading check only.

## Optional algebra check

```sh
python -m pip install -r verification/requirements.txt
python verification/verify.py
```

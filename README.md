# P3 · Quintic instability at the critical depth

[Index](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.md) · [简体中文](README.zh-CN.md) · [Source guide](HPTBW/README.md)

[![P3 Lean verification](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p3)](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap3)

## Original passage

> “We conjecture that HPT–BW Stokes waves with α = 1.1862... do not have a p = 3 instability, even beyond O(ε³).”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**§5, p. 12, discussion of Figure 6 after (53)**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12)

## Main result

At the depth where the cubic coupling vanishes for p = 3, growth persists at fifth order. This gives a counterexample to the stability conjecture in Section 5.

Fix the critical root α∗ in (1.1862011336998, 1.1862011337000) before taking the small-amplitude limit. Along a suitable Floquet path the growth rate divided by ∣ε∣⁵ tends to a positive constant.

Substituting the rounded value 1.1862 leaves a nonzero cubic term. Lean proves the counterexample at the exact root. Identifying it with Figure 6 of the paper also uses the external interval calculation described in the notes.

## Proof outline

| Argument | Lean source |
| --- | --- |
| Critical parameter certificate | [`P3Certificate.lean`](HPTBW/Certificates/Cubic/P3Certificate.lean) |
| Fifth-order instability | [`FiveMain.lean`](HPTBW/Instability/Quintic/FiveMain.lean) |
| Original coefficient and counterexample | [`P3Correspondence.lean`](HPTBW/P3Correspondence.lean) |

## Lean 4 formal proof

[`counterexample`](https://github.com/DZHResearch/HPTBW-formalization/blob/0656f903e8fa8d4c4fc4e40b146f3a748cf0ea9e/HPTBW/P3Correspondence.lean#L106) · [Mathematical notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/0656f903e8fa8d4c4fc4e40b146f3a748cf0ea9e/docs/P3Correspondence.md)

[Sign convention in the original paper](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/docs/P3Signed.md)

```lean
import HPTBW

#check HPTBW.CDT.critical_zero
#check HPTBW.CDT.counterexample
```

## Build and verification

Run these commands from the repository root on branch `p3`.

```sh
lake exe cache get
lake build
```

[Theorem axiom audit](verification/TheoremAudit.lean) · [Kernel replay](verification/CorrespondenceReplay.lean) · [Comparator configuration](verification/comparator.json) · [Workflow](.github/workflows/lean.yml)

Related  ·  [A3 Branches for p = 3](https://github.com/DZHResearch/HPTBW-formalization/blob/a3/README.md) · [P4 Higher orders](https://github.com/DZHResearch/HPTBW-formalization/blob/p4/README.md)

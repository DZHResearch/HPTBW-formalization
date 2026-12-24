# A3 · Analytic spectral branches for mode gap three

[Index](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.md) · [简体中文](README.zh-CN.md) · [Source guide](HPTBW/README.md)

[![A3 Lean verification](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=a3)](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa3)

## Original passage

> “Then, the spectral data (25) give rise to the p = 3 high-frequency instability. We assume these data and the Floquet exponent vary analytically with ε.”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**§5, p. 12, opening paragraph, referring to (25)**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12)

## Main result

At every positive depth, both normalized eigenpairs extend analytically through zero amplitude along the constructed family of p = 3 Floquet paths.

For each admissible interior parameter the two branches extend to both signs of amplitude. The central path exists at every positive depth, including the depth where the cubic coupling vanishes.

## Proof outline

| Argument | Lean source |
| --- | --- |
| Rescaling | [`A3Scale.lean`](HPTBW/Analyticity/ThirdCollision/A3Scale.lean) |
| Analytic roots | [`A3Roots.lean`](HPTBW/Analyticity/ThirdCollision/A3Roots.lean) |
| Branch construction | [`A3Branch.lean`](HPTBW/Analyticity/ThirdCollision/A3Branch.lean) |
| Analyticity along the path family | [`A3.lean`](HPTBW/A3.lean) |

## Lean 4 formal proof

[`a3`](https://github.com/DZHResearch/HPTBW-formalization/blob/e73bf63f07249a202faa8e201c8c12ca0887346c/HPTBW/A3.lean#L105) · [Mathematical notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/e73bf63f07249a202faa8e201c8c12ca0887346c/docs/A3.md)

```lean
import HPTBW

#check HPTBW.A3.a3
```

## Build and verification

Run these commands from the repository root on branch `a3`.

```sh
lake exe cache get
lake build
```

[Theorem axiom audit](verification/TheoremAudit.lean) · [Kernel replay](verification/A3Replay.lean) · [Comparator configuration](verification/comparator.json) · [Workflow](.github/workflows/lean.yml)

Related  ·  [P3 Quintic instability](https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.md)

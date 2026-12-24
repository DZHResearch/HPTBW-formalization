# A1 · When are eigenpairs analytic in amplitude?

[Index](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.md) · [简体中文](README.zh-CN.md) · [Source guide](HPTBW/README.md)

[![A1 Lean verification](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=a1)](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa1)

## Original passage

> “As &#124;ε&#124; increases, we assume the spectral data vary analytically [24] with ε:”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**§4.1, p. 7, immediately before (26)**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7)

## Main result

For p = 2, normalized eigenpairs can be chosen analytically at the fixed collision exponent or along interior analytic paths. Analyticity can fail at an endpoint crossing.

Consider μ = μ₀ + ε²t(ε) with t real analytic at zero. Normalized eigenpairs can be chosen analytically if the discriminant stays nonnegative or nonpositive near zero.

## Proof outline

| Argument | Lean source |
| --- | --- |
| Local graph | [`A1Graph.lean`](HPTBW/Analyticity/Eigenpairs/A1Graph.lean) |
| Analyticity criterion | [`A1Criterion.lean`](HPTBW/Analyticity/Eigenpairs/A1Criterion.lean) |
| Endpoint paths | [`A1Paths.lean`](HPTBW/Analyticity/Eigenpairs/A1Paths.lean) |
| Eigenpair selection | [`A1.lean`](HPTBW/A1.lean) |

## Lean 4 formal proof

[`a1`](https://github.com/DZHResearch/HPTBW-formalization/blob/7baf22b59ba0b5ed845b7cee3c7b38695fc309ae/HPTBW/A1.lean#L110) · [Mathematical notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/7baf22b59ba0b5ed845b7cee3c7b38695fc309ae/docs/A1.md)

```lean
import HPTBW

#check HPTBW.Physical.a1
```

## Build and verification

Run these commands from the repository root on branch `a1`.

```sh
lake exe cache get
lake build
```

[Theorem axiom audit](verification/TheoremAudit.lean) · [Kernel replay](verification/A1Replay.lean) · [Comparator configuration](verification/comparator.json) · [Workflow](.github/workflows/lean.yml)

Related  ·  [A2 Floquet exponent](https://github.com/DZHResearch/HPTBW-formalization/blob/a2/README.md)

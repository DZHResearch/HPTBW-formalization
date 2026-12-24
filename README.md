# A2 · Analytic paths across the unstable interval

[Index](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.md) · [简体中文](README.zh-CN.md) · [Source guide](HPTBW/README.md)

[![A2 Lean verification](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=a2)](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa2)

## Original passage

> “To account for this dependence, we formally assume that the Floquet exponent depends analytically on ε as well:”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**§4.1, p. 7, immediately before (30)**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7)

## Main result

For p = 2, a family of analytic Floquet paths covers the local unstable interval and tracks both endpoints and the unique maximizer of growth.

On the scale μ = μ₀ + ε²t, the two endpoints and the maximizer are analytic functions of amplitude. Varying the path parameter at a fixed small nonzero amplitude sweeps out the interval.

## Proof outline

| Argument | Lean source |
| --- | --- |
| Statement | [`A2Statement.lean`](HPTBW/Analyticity/Floquet/A2Statement.lean) |
| Interval geometry | [`A2Geometry.lean`](HPTBW/Analyticity/Floquet/A2Geometry.lean) |
| Analytic paths | [`A2Paths.lean`](HPTBW/Analyticity/Floquet/A2Paths.lean) |
| Coverage theorem | [`A2.lean`](HPTBW/A2.lean) |

## Lean 4 formal proof

[`a2`](https://github.com/DZHResearch/HPTBW-formalization/blob/dcee0818945c1d31e7d7fdf57b206b209c180ea9/HPTBW/A2.lean#L26) · [Mathematical notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/dcee0818945c1d31e7d7fdf57b206b209c180ea9/docs/A2.md)

```lean
import HPTBW

#check HPTBW.Physical.a2
```

## Build and verification

Run these commands from the repository root on branch `a2`.

```sh
lake exe cache get
lake build
```

[Theorem axiom audit](verification/TheoremAudit.lean) · [Kernel replay](verification/A2Replay.lean) · [Comparator configuration](verification/comparator.json) · [Workflow](.github/workflows/lean.yml)

Related  ·  [P2 Shape of the local isola](https://github.com/DZHResearch/HPTBW-formalization/blob/p2/README.md) · [A1 Normalized eigenpairs](https://github.com/DZHResearch/HPTBW-formalization/blob/a1/README.md)

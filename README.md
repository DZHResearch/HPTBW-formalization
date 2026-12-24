# P2 · A closed spectral isola near the p = 2 collision

[Index](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.md) · [简体中文](README.zh-CN.md) · [Source guide](HPTBW/README.md)

[![P2 Lean verification](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p2)](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap2)

## Original passage

> “For μ₂ ∈ (M<sub>2,−</sub>, M<sub>2,+</sub>), a quick calculation shows that (46) parameterizes an ellipse asymptotic to the numerically observed p = 2 high-frequency isola (Figure 4).”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**§4.3, p. 10, first paragraph after Figure 3, referring to (46) and Figure 4**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10)

## Main result

As the Floquet exponent μ varies, the growing and decaying branches meet at two endpoints. Their closed curve approaches an ellipse after rescaling by ε².

P1 gives one value of μ with growth. Writing μ = μ₀ + ε²t identifies every periodic Bloch eigenvalue in the specified local window, the endpoints of the unstable interval and the maximum growth rate.

## Proof outline

| Argument | Lean source |
| --- | --- |
| Local isola | [`P2Statement.lean`](HPTBW/Instability/Isola/P2Statement.lean) |
| Two-dimensional reduction | [`P2Reduction.lean`](HPTBW/Instability/Isola/P2Reduction.lean) |
| Closed curve | [`P2Oval.lean`](HPTBW/Instability/Isola/P2Oval.lean) |
| Elliptic limit | [`P2Ellipse.lean`](HPTBW/Instability/Isola/P2Ellipse.lean) |

## Lean 4 formal proof

[`p2_ellipse`](https://github.com/DZHResearch/HPTBW-formalization/blob/6f987fe91bf463c9b458a787bea03087a34e3752/HPTBW/P2.lean#L63) · [Mathematical notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/6f987fe91bf463c9b458a787bea03087a34e3752/docs/P2.md)

```lean
import HPTBW

#check HPTBW.Physical.p2
#check HPTBW.Physical.p2_oval
#check HPTBW.Physical.p2_ellipse
```

## Build and verification

Run these commands from the repository root on branch `p2`.

```sh
lake exe cache get
lake build
```

[Theorem axiom audit](verification/TheoremAudit.lean) · [Kernel replay](verification/P2Replay.lean) · [Comparator configuration](verification/comparator.json) · [Workflow](.github/workflows/lean.yml)

Related  ·  [P1 Quadratic instability](https://github.com/DZHResearch/HPTBW-formalization/blob/main/docs/P1.md) · [A2 Floquet exponent](https://github.com/DZHResearch/HPTBW-formalization/blob/a2/README.md)

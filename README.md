# P4 · Growth at higher mode gaps and a sixth-order exception

[Index](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.md) · [简体中文](README.zh-CN.md) · [Source guide](HPTBW/README.md)

[![P4 Lean verification](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p4)](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap4)

## Original passage

> “We restrict to p = 2 and p = 3 in this work, but our method can provide asymptotic expressions for p > 3 isolas. We conjecture that this method yields the first real-component correction of the isola at O(ε<sup>p</sup>), similar to the cases p = 2 and p = 3.”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**§6, p. 18, paragraph beginning “We restrict”**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=18)

## Main result

For each fixed integer p ≥ 4, the local isola width and peak growth are of order p outside a finite set of depths. At one exceptional depth for p = 4 both are of order six.

The order-p upper bound holds at every positive depth. The exceptional set depends on p. Outside that set the leading coefficient is nonzero, which fixes the first nonvanishing order.

Sixth-order growth is compatible with the O(εᵖ) upper bound. It rules out a nonzero order-p coefficient at every depth.

## Proof outline

| Argument | Lean source |
| --- | --- |
| Growth law and exceptional set | [`HighOrder.lean`](HPTBW/HigherOrder/Growth/HighOrder.lean) |
| Local isola | [`ArcBridge.lean`](HPTBW/HigherOrder/Isola/ArcBridge.lean) |
| Sixth-order growth | [`SixMain.lean`](HPTBW/Instability/SixthOrder/SixMain.lean) |
| Both main theorems | [`ArcMain.lean`](HPTBW/ArcMain.lean) |

## Lean 4 formal proof

[`general_isola`](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L44) · [`sixth_isola`](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L58) · [Mathematical notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/docs/P4.md)

```lean
import HPTBW

#check HPTBW.AllOp.general_isola
#check HPTBW.AllOp.sixth_isola
```

## Build and verification

Run these commands from the repository root on branch `p4`.

```sh
lake exe cache get
lake build
```

[Theorem axiom audit](verification/TheoremAudit.lean) · [Kernel replay](verification/ArcReplay.lean) · [Comparator configuration](verification/comparator.json) · [Workflow](.github/workflows/lean.yml)

Related  ·  [P3 Quintic instability](https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.md) · [P5 Collision wavenumber](https://github.com/DZHResearch/HPTBW-formalization/blob/p5/README.md)

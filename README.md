# P4 · Growth at higher mode gaps and a sixth-order exception

[简体中文](README.zh-CN.md) · [All results](https://github.com/DZHResearch/HPTBW-formalization/tree/main) · [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/HPTBW/ArcMain.lean#L44) · [Proof notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/docs/P4.md)

For each fixed integer p ≥ 4, the local isola width and peak growth are of order p outside a finite set of depths. At one exceptional depth for p = 4 both are of order six.

## Statement and scope

The order-p upper bound holds at every positive depth. The exceptional set depends on p. Outside that set the leading coefficient is nonzero, which fixes the first nonvanishing order.

At the specified p = 4 depth, the quartic coefficient vanishes and the sixth-order coefficient is positive. This rules out a nonzero order-p term at every depth and is consistent with the paper’s big-O bound.

[sixth_isola](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/HPTBW/ArcMain.lean#L58) · [ArcSolvability](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/HPTBW/ArcSolvability.lean#L81)

Related results  [P3 Quintic instability at the critical depth](https://github.com/DZHResearch/HPTBW-formalization/tree/p3) · [P5 A three-term expansion for the collision wavenumber](https://github.com/DZHResearch/HPTBW-formalization/tree/p5)

We consider small, real, even, right-traveling Stokes waves of equation (8) with both integration constants zero. Instability means a linearized Bloch eigenvalue has positive real part.

[f6b9bb34](https://github.com/DZHResearch/HPTBW-formalization/commit/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c) · [GitHub Actions](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap4) · [Comparator](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/comparator.json)

## Source and citation

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [p. 18](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=18). Cite the branch and commit used for the formalization.

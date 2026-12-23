# P2 · A closed spectral isola near the p = 2 collision

[简体中文](README.zh-CN.md) · [All results](https://github.com/DZHResearch/HPTBW-formalization/tree/main) · [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/d3d1a7a8d0475ba1ab8ce215e9f13eafabfbadea/HPTBW/P2.lean#L63) · [Proof notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/d3d1a7a8d0475ba1ab8ce215e9f13eafabfbadea/docs/P2.md)

As the Floquet exponent μ varies, the growing and decaying branches meet at two endpoints. Their closed curve approaches an ellipse after rescaling by ε².

## Statement and scope

P1 gives one value of μ with growth. Writing μ = μ₀ + ε²t identifies every periodic Bloch eigenvalue in the specified local window, the endpoints of the unstable interval and the maximum growth rate.

Related results  [P1 Quadratic instability at every positive depth](https://github.com/DZHResearch/HPTBW-formalization/tree/main) · [A1 When are eigenpairs analytic in amplitude?](https://github.com/DZHResearch/HPTBW-formalization/tree/a1) · [A2 Analytic paths across the unstable interval](https://github.com/DZHResearch/HPTBW-formalization/tree/a2)

We consider small, real, even, right-traveling Stokes waves of equation (8) with both integration constants zero. Instability means a linearized Bloch eigenvalue has positive real part.

[d3d1a7a8](https://github.com/DZHResearch/HPTBW-formalization/commit/d3d1a7a8d0475ba1ab8ce215e9f13eafabfbadea) · [GitHub Actions](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap2) · [Comparator](https://github.com/DZHResearch/HPTBW-formalization/blob/d3d1a7a8d0475ba1ab8ce215e9f13eafabfbadea/comparator.json)

## Source and citation

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [p. 10](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10). Cite the branch and commit used for the formalization.

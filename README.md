# A2 · Analytic paths across the unstable interval

[简体中文](README.zh-CN.md) · [All results](https://github.com/DZHResearch/HPTBW-formalization/tree/main) · [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/46acabc1d0e52ff228b9597140ce9cc7408bc430/HPTBW/A2.lean#L26) · [Proof notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/46acabc1d0e52ff228b9597140ce9cc7408bc430/docs/A2.md)

For p = 2, a family of analytic Floquet paths covers the local unstable interval and tracks both endpoints and the unique maximizer of growth.

## Statement and scope

On the scale μ = μ₀ + ε²t, the two endpoints and the maximizer are analytic functions of amplitude. Varying the path parameter at a fixed small nonzero amplitude sweeps out the interval.

The analytic object here is the Floquet exponent. Choosing analytic eigenpairs along a path requires the discriminant analysis in A1.

Related results  [P2 A closed spectral isola near the p = 2 collision](https://github.com/DZHResearch/HPTBW-formalization/tree/p2) · [A1 When are eigenpairs analytic in amplitude?](https://github.com/DZHResearch/HPTBW-formalization/tree/a1)

We consider small, real, even, right-traveling Stokes waves of equation (8) with both integration constants zero. Instability means a linearized Bloch eigenvalue has positive real part.

[46acabc1](https://github.com/DZHResearch/HPTBW-formalization/commit/46acabc1d0e52ff228b9597140ce9cc7408bc430) · [GitHub Actions](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa2) · [Comparator](https://github.com/DZHResearch/HPTBW-formalization/blob/46acabc1d0e52ff228b9597140ce9cc7408bc430/comparator.json)

## Source and citation

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [p. 7](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7). Cite the branch and commit used for the formalization.

# A1 · When are eigenpairs analytic in amplitude?

[简体中文](README.zh-CN.md) · [All results](https://github.com/DZHResearch/HPTBW-formalization/tree/main) · [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/b91164930d7b0740e1737558311fcdc68c8efeb8/HPTBW/A1.lean#L110) · [Proof notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/b91164930d7b0740e1737558311fcdc68c8efeb8/docs/A1.md)

For p = 2, normalized eigenpairs can be chosen analytically at the fixed collision exponent or along interior analytic paths. Analyticity can fail at an endpoint crossing.

## Statement and scope

Consider μ = μ₀ + ε²t(ε) with t real analytic at zero. Normalized eigenpairs can be chosen analytically if the discriminant stays nonnegative or nonpositive near zero.

The discriminant can change sign when an analytic path crosses an endpoint. Analyticity of μ alone therefore leaves the eigenvalue and normalized eigenfunction to be checked.

Related results  [P2 A closed spectral isola near the p = 2 collision](https://github.com/DZHResearch/HPTBW-formalization/tree/p2) · [A2 Analytic paths across the unstable interval](https://github.com/DZHResearch/HPTBW-formalization/tree/a2)

We consider small, real, even, right-traveling Stokes waves of equation (8) with both integration constants zero. Instability means a linearized Bloch eigenvalue has positive real part.

[b9116493](https://github.com/DZHResearch/HPTBW-formalization/commit/b91164930d7b0740e1737558311fcdc68c8efeb8) · [GitHub Actions](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa1) · [Comparator](https://github.com/DZHResearch/HPTBW-formalization/blob/b91164930d7b0740e1737558311fcdc68c8efeb8/comparator.json)

## Source and citation

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [p. 7](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7). Cite the branch and commit used for the formalization.

# P3 · Quintic instability at the critical depth

[简体中文](README.zh-CN.md) · [All results](https://github.com/DZHResearch/HPTBW-formalization/tree/main) · [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/fe3dc29270bea95fca55ab9b713453368b22a90a/HPTBW/P3Correspondence.lean#L106) · [Proof notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/fe3dc29270bea95fca55ab9b713453368b22a90a/docs/P3Correspondence.md)

At the depth where the cubic coupling vanishes for p = 3, growth persists at fifth order. This gives a counterexample to the stability conjecture in Section 5.

## Statement and scope

Fix the critical root α∗ in (1.1862011336998, 1.1862011337000) before taking the small-amplitude limit. Along a suitable Floquet path the growth rate divided by ∣ε∣⁵ tends to a positive constant.

Substituting the rounded value 1.1862 leaves a nonzero cubic term. Lean proves the counterexample at the exact root. Identifying it with Figure 6 of the paper also uses the external interval calculation described in the notes.

[Fifth-order calculation](docs/P3.md) · [Further sign checks (p4)](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/docs/P3Signed.md)

Related results  [A3 Analytic spectral branches for mode gap three](https://github.com/DZHResearch/HPTBW-formalization/tree/a3) · [P4 Growth at higher mode gaps and a sixth-order exception](https://github.com/DZHResearch/HPTBW-formalization/tree/p4)

We consider small, real, even, right-traveling Stokes waves of equation (8) with both integration constants zero. Instability means a linearized Bloch eigenvalue has positive real part.

[fe3dc292](https://github.com/DZHResearch/HPTBW-formalization/commit/fe3dc29270bea95fca55ab9b713453368b22a90a) · [GitHub Actions](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap3) · [Comparator](https://github.com/DZHResearch/HPTBW-formalization/blob/fe3dc29270bea95fca55ab9b713453368b22a90a/comparator.json)

## Source and citation

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [p. 12](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12). Cite the branch and commit used for the formalization.

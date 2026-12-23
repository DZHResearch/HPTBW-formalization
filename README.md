# P5 · A three-term expansion for the collision wavenumber

[简体中文](README.zh-CN.md) · [All results](https://github.com/DZHResearch/HPTBW-formalization/tree/main) · [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/8c8b77bb84e4d496db2e39db2b42057c4ba34c3b/HPTBW/P5.lean#L50) · [Proof notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/8c8b77bb84e4d496db2e39db2b42057c4ba34c3b/docs/P5.md)

At fixed α > 0 the magnitude of the collision wavenumber grows quadratically with the mode gap, with leading coefficient tanh(α)/4.

## Statement and scope

Let q be the absolute value of the integer mode gap p. As q → ∞ the collision wavenumber satisfies the following expansion.

**∣k(p, α)∣ = (tanh α / 4) q² + q / 2 + 1 / (4 tanh α) + o(1).**

This locates the collision at zero amplitude. The remainder o(1) tends to zero with depth held fixed. P4 takes a different limit, keeping the mode gap fixed as the amplitude vanishes.

Related results  [P4 Growth at higher mode gaps and a sixth-order exception](https://github.com/DZHResearch/HPTBW-formalization/tree/p4)

[8c8b77bb](https://github.com/DZHResearch/HPTBW-formalization/commit/8c8b77bb84e4d496db2e39db2b42057c4ba34c3b) · [GitHub Actions](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap5) · [Comparator](https://github.com/DZHResearch/HPTBW-formalization/blob/8c8b77bb84e4d496db2e39db2b42057c4ba34c3b/comparator.json)

## Source and citation

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [p. 21](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=21). Cite the branch and commit used for the formalization.

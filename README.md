# A1 · When are eigenpairs analytic in amplitude?

[Index](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.md) · [简体中文](README.zh-CN.md)

## Original passage

> “As &#124;ε&#124; increases, we assume the spectral data vary analytically [24] with ε:”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**§4.1, p. 7, immediately before (26)**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7)

## Our result

For p = 2, normalized eigenpairs can be chosen analytically at the fixed collision exponent or along interior analytic paths. Analyticity can fail at an endpoint crossing.

Consider μ = μ₀ + ε²t(ε) with t real analytic at zero. Normalized eigenpairs can be chosen analytically if the discriminant stays nonnegative or nonpositive near zero.

## Lean 4 formal proof

[`a1`](https://github.com/DZHResearch/HPTBW-formalization/blob/7baf22b59ba0b5ed845b7cee3c7b38695fc309ae/HPTBW/A1.lean#L110) · [Mathematical notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/7baf22b59ba0b5ed845b7cee3c7b38695fc309ae/docs/A1.md)

Related  ·  [A2 Floquet exponent](https://github.com/DZHResearch/HPTBW-formalization/blob/a2/README.md)

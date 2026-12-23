# From the paper to the Lean statements

[Overview](../README.md) · [Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136)

The identifiers are local to this project. Quotations retain the original spelling, including “wavenumer” in P1.

## P1 · Quadratic instability at every positive depth

<a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10">p. 10, after (49)</a>

> “We conjecture that HPT–BW Stokes waves of any wavenumer experience a p = 2 high-frequency instability at O(ε²).”

For every α > 0, the p = 2 collision produces a growing mode with leading growth rate C(α)ε², where C(α) > 0.

[Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/ae1b7be044185b403acd6c4724f3cbb2fe78c2ec/Physical.lean#L38) · [Proof notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/ae1b7be044185b403acd6c4724f3cbb2fe78c2ec/docs/Proof.md)

## P2 · A closed spectral isola near the p = 2 collision

<a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10">p. 10, below Fig. 3</a>

> “For μ₂ ∈ (M<sub>2,−</sub>, M<sub>2,+</sub>), a quick calculation shows that (46) parameterizes an ellipse asymptotic to the numerically observed p = 2 high-frequency isola (Figure 4).”

As the Floquet exponent μ varies, the growing and decaying branches meet at two endpoints. Their closed curve approaches an ellipse after rescaling by ε².

[Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/d3d1a7a8d0475ba1ab8ce215e9f13eafabfbadea/HPTBW/P2.lean#L63) · [Proof notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/d3d1a7a8d0475ba1ab8ce215e9f13eafabfbadea/docs/P2.md)

## P3 · Quintic instability at the critical depth

<a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12">p. 12, after (53)</a>

> “We conjecture that HPT–BW Stokes waves with α = 1.1862... do not have a p = 3 instability, even beyond O(ε³).”

At the depth where the cubic coupling vanishes for p = 3, growth persists at fifth order. This gives a counterexample to the stability conjecture in Section 5.

[Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/fe3dc29270bea95fca55ab9b713453368b22a90a/HPTBW/P3Correspondence.lean#L106) · [Proof notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/fe3dc29270bea95fca55ab9b713453368b22a90a/docs/P3Correspondence.md)

## P4 · Growth at higher mode gaps and a sixth-order exception

<a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=18">p. 18, §6, ¶2</a>

> “We conjecture that this method yields the first real-component correction of the isola at O(ε<sup>p</sup>), similar to the cases p = 2 and p = 3.”

For each fixed integer p ≥ 4, the local isola width and peak growth are of order p outside a finite set of depths. At one exceptional depth for p = 4 both are of order six.

[Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/HPTBW/ArcMain.lean#L44) · [Proof notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/docs/P4.md)

## P5 · A three-term expansion for the collision wavenumber

<a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=21">p. 21, Lemma A3, item 2</a>

> “Formal arguments suggest quadratic growth in this limit.”

At fixed α > 0 the magnitude of the collision wavenumber grows quadratically with the mode gap, with leading coefficient tanh(α)/4.

[Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/8c8b77bb84e4d496db2e39db2b42057c4ba34c3b/HPTBW/P5.lean#L50) · [Proof notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/8c8b77bb84e4d496db2e39db2b42057c4ba34c3b/docs/P5.md)

## A1 · When are eigenpairs analytic in amplitude?

<a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7">p. 7, before (26)</a>

> “As &#124;ε&#124; increases, we assume the spectral data vary analytically [24] with ε:”

For p = 2, normalized eigenpairs can be chosen analytically at the fixed collision exponent or along interior analytic paths. Analyticity can fail at an endpoint crossing.

[Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/b91164930d7b0740e1737558311fcdc68c8efeb8/HPTBW/A1.lean#L110) · [Proof notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/b91164930d7b0740e1737558311fcdc68c8efeb8/docs/A1.md)

## A2 · Analytic paths across the unstable interval

<a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7">p. 7, before (30)</a>

> “To account for this dependence, we formally assume that the Floquet exponent depends analytically on ε as well:”

For p = 2, a family of analytic Floquet paths covers the local unstable interval and tracks both endpoints and the unique maximizer of growth.

[Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/46acabc1d0e52ff228b9597140ce9cc7408bc430/HPTBW/A2.lean#L26) · [Proof notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/46acabc1d0e52ff228b9597140ce9cc7408bc430/docs/A2.md)

## A3 · Analytic spectral branches for mode gap three

<a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12">p. 12, §5, ¶1</a>

> “We assume these data and the Floquet exponent vary analytically with ε.”

At every positive depth, both normalized eigenpairs extend analytically through zero amplitude along the constructed family of p = 3 Floquet paths.

[Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/b4609d53a4a18d1dd52b52b26102545d2ea5ce5b/HPTBW/A3.lean#L105) · [Proof notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/b4609d53a4a18d1dd52b52b26102545d2ea5ce5b/docs/A3.md)

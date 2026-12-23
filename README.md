# High-frequency instability of HPT–BW Stokes waves

[简体中文](README.zh-CN.md) · [Paper crosswalk](docs/PaperAlignment.md) · [Annotated PDF](docs/CDT-2021-annotated.pdf)

When two spectral branches meet on the imaginary axis, does a small wave amplitude produce growth? For **p = 2**, it does at every positive depth. For **p = 3**, growth persists at **fifth order** at the critical depth where the cubic coupling vanishes.

This Lean 4 project studies the HPT–Boussinesq–Whitham model of [Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136). Here p is the Fourier mode gap, ε the first cosine coefficient and α the dimensionless depth.

![Isola and power laws](docs/isola.svg)

*Schematic. The left panel shows the limiting ellipse in P2. Unit-coefficient powers on the right illustrate the orders in P1, P3 and the P4 exception, without comparing actual rates.*

## Main results

P1 and P2 concern the same collision. P1 opens the main branch guide. Other IDs open their respective branches.

| ID | Result | Proof |
| --- | --- | --- |
| [P1](docs/README.md) | For every α > 0, the p = 2 collision produces a growing mode with leading growth rate C(α)ε², where C(α) > 0. | [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/ae1b7be044185b403acd6c4724f3cbb2fe78c2ec/Physical.lean#L38) |
| [P2](https://github.com/DZHResearch/HPTBW-formalization/tree/p2) | As the Floquet exponent μ varies, the growing and decaying branches meet at two endpoints. Their closed curve approaches an ellipse after rescaling by ε². | [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/d3d1a7a8d0475ba1ab8ce215e9f13eafabfbadea/HPTBW/P2.lean#L63) |
| [P3](https://github.com/DZHResearch/HPTBW-formalization/tree/p3) | At the depth where the cubic coupling vanishes for p = 3, growth persists at fifth order. This gives a counterexample to the stability conjecture in Section 5. | [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/fe3dc29270bea95fca55ab9b713453368b22a90a/HPTBW/P3Correspondence.lean#L106) |
| [P4](https://github.com/DZHResearch/HPTBW-formalization/tree/p4) | For each fixed integer p ≥ 4, the local isola width and peak growth are of order p outside a finite set of depths. At one exceptional depth for p = 4 both are of order six. | [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/HPTBW/ArcMain.lean#L44) |
| [P5](https://github.com/DZHResearch/HPTBW-formalization/tree/p5) | At fixed α > 0 the magnitude of the collision wavenumber grows quadratically with the mode gap, with leading coefficient tanh(α)/4. | [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/8c8b77bb84e4d496db2e39db2b42057c4ba34c3b/HPTBW/P5.lean#L50) |

## Analyticity assumptions

| ID | Result | Proof |
| --- | --- | --- |
| [A1](https://github.com/DZHResearch/HPTBW-formalization/tree/a1) | For p = 2, normalized eigenpairs can be chosen analytically at the fixed collision exponent or along interior analytic paths. Analyticity can fail at an endpoint crossing. | [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/b91164930d7b0740e1737558311fcdc68c8efeb8/HPTBW/A1.lean#L110) |
| [A2](https://github.com/DZHResearch/HPTBW-formalization/tree/a2) | For p = 2, a family of analytic Floquet paths covers the local unstable interval and tracks both endpoints and the unique maximizer of growth. | [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/46acabc1d0e52ff228b9597140ce9cc7408bc430/HPTBW/A2.lean#L26) |
| [A3](https://github.com/DZHResearch/HPTBW-formalization/tree/a3) | At every positive depth, both normalized eigenpairs extend analytically through zero amplitude along the constructed family of p = 3 Floquet paths. | [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/b4609d53a4a18d1dd52b52b26102545d2ea5ce5b/HPTBW/A3.lean#L105) |

We consider small, real, even, right-traveling Stokes waves of equation (8) with both integration constants zero. Instability means a linearized Bloch eigenvalue has positive real part.

[P1 audit](verification/README.md)

[ae1b7be0](https://github.com/DZHResearch/HPTBW-formalization/commit/ae1b7be044185b403acd6c4724f3cbb2fe78c2ec) · [GitHub Actions](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Amain) · [Comparator](https://github.com/DZHResearch/HPTBW-formalization/blob/ae1b7be044185b403acd6c4724f3cbb2fe78c2ec/comparator.json)

## Source and citation

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [p. 10](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10). Cite the branch and commit used for the formalization.

The article and project annotations are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Download the PDF to use the first-page index.

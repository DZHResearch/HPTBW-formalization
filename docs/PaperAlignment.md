# Statements in the original paper

[Index](../README.md) · [Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

The project assigns the identifiers. Quotations preserve the original spelling.

## [P1 · Quadratic instability](https://github.com/DZHResearch/HPTBW-formalization/blob/main/docs/P1.md)

[**§4.3, p. 10, after (49) and before Figure 3**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10)

> “We conjecture that HPT–BW Stokes waves of any wavenumer experience a p = 2 high-frequency instability at O(ε²).”

The conjecture holds for every positive wavenumber at p = 2.<br>
Lean 4 · [View proof](https://github.com/DZHResearch/HPTBW-formalization/blob/68aa8284361d2cfbbe456004fbcbbb76548a99f8/Physical.lean#L38)

## [P2 · Shape of the local isola](https://github.com/DZHResearch/HPTBW-formalization/blob/p2/README.md)

[**§4.3, p. 10, first paragraph after Figure 3, referring to (46) and Figure 4**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10)

> “For μ₂ ∈ (M<sub>2,−</sub>, M<sub>2,+</sub>), a quick calculation shows that (46) parameterizes an ellipse asymptotic to the numerically observed p = 2 high-frequency isola (Figure 4).”

At p = 2 the branches form a closed curve that approaches an ellipse after rescaling.<br>
Lean 4 · [View proof](https://github.com/DZHResearch/HPTBW-formalization/blob/6f987fe91bf463c9b458a787bea03087a34e3752/HPTBW/P2.lean#L63)

## [P3 · Quintic instability](https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.md)

[**§5, p. 12, discussion of Figure 6 after (53)**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12)

> “We conjecture that HPT–BW Stokes waves with α = 1.1862... do not have a p = 3 instability, even beyond O(ε³).”

Counterexample. Growth persists at fifth order when the cubic coupling vanishes for p = 3.<br>
Lean 4 · [Counterexample](https://github.com/DZHResearch/HPTBW-formalization/blob/0656f903e8fa8d4c4fc4e40b146f3a748cf0ea9e/HPTBW/P3Correspondence.lean#L106)

## [P4 · Higher orders](https://github.com/DZHResearch/HPTBW-formalization/blob/p4/README.md)

[**§6, p. 18, paragraph beginning “We restrict”**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=18)

> “We restrict to p = 2 and p = 3 in this work, but our method can provide asymptotic expressions for p > 3 isolas. We conjecture that this method yields the first real-component correction of the isola at O(ε<sup>p</sup>), similar to the cases p = 2 and p = 3.”

For fixed p ≥ 4, order p holds outside finitely many depths. One p = 4 case has order six.<br>
Lean 4 · [General](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L44) · [Sixth](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L58)

## [P5 · Collision wavenumber](https://github.com/DZHResearch/HPTBW-formalization/blob/p5/README.md)

[**Appendix B, p. 21, second consequence of Lemma A3**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=21)

> “In fact, the sequence {k(p; α)} must grow at least linearly as |p| → ∞. Formal arguments suggest quadratic growth in this limit.”

At fixed positive depth the magnitude grows quadratically with the mode gap.<br>
Lean 4 · [View proof](https://github.com/DZHResearch/HPTBW-formalization/blob/670a6dcb2c9906605c3c2bcd13bd38d490690f0e/HPTBW/P5.lean#L50)

## [A1 · Normalized eigenpairs](https://github.com/DZHResearch/HPTBW-formalization/blob/a1/README.md)

[**§4.1, p. 7, immediately before (26)**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7)

> “As &#124;ε&#124; increases, we assume the spectral data vary analytically [24] with ε:”

At p = 2 analytic selection along interior analytic paths can fail when extended across an endpoint.<br>
Lean 4 · [View proof](https://github.com/DZHResearch/HPTBW-formalization/blob/7baf22b59ba0b5ed845b7cee3c7b38695fc309ae/HPTBW/A1.lean#L110)

## [A2 · Floquet exponent](https://github.com/DZHResearch/HPTBW-formalization/blob/a2/README.md)

[**§4.1, p. 7, immediately before (30)**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7)

> “To account for this dependence, we formally assume that the Floquet exponent depends analytically on ε as well:”

Analytic paths cover the local p = 2 unstable interval and track both endpoints and peak growth.<br>
Lean 4 · [View proof](https://github.com/DZHResearch/HPTBW-formalization/blob/dcee0818945c1d31e7d7fdf57b206b209c180ea9/HPTBW/A2.lean#L26)

## [A3 · Branches for p = 3](https://github.com/DZHResearch/HPTBW-formalization/blob/a3/README.md)

[**§5, p. 12, opening paragraph, referring to (25)**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12)

> “Then, the spectral data (25) give rise to the p = 3 high-frequency instability. We assume these data and the Floquet exponent vary analytically with ε.”

Both eigenpairs extend analytically along the constructed family of paths at every positive depth.<br>
Lean 4 · [View proof](https://github.com/DZHResearch/HPTBW-formalization/blob/e73bf63f07249a202faa8e201c8c12ca0887346c/HPTBW/A3.lean#L105)

## Isola and growth orders

![Schematic](isola.svg)

The left panel shows the limiting ellipse in P2. The powers on the right illustrate growth orders in P1, P3 and the P4 exception using unit coefficients.

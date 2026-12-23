# Formal proofs of statements and conjectures

**[High-Frequency Instabilities of a Boussinesq–Whitham System: A Perturbative Approach](https://doi.org/10.3390/fluids6040136)**<br>
Ryan Creedon, Bernard Deconinck & Olga Trichtchenko · *Fluids* **6** (2021), 136

[简体中文](README.zh-CN.md) · [Paper excerpts](docs/PaperAlignment.md) · [Annotated PDF](docs/CDT-2021-annotated.pdf)

This Lean 4 formalization addresses five mathematical questions and three analyticity assumptions from the paper. Here p denotes the Fourier mode gap.

## Statements and conjectures

| Topic | Result | Lean 4 proof |
| --- | --- | --- |
| [P1 · Quadratic instability](https://github.com/DZHResearch/HPTBW-formalization/blob/main/docs/P1.md) | The conjecture holds for every positive wavenumber at p = 2. | [View proof](https://github.com/DZHResearch/HPTBW-formalization/blob/68aa8284361d2cfbbe456004fbcbbb76548a99f8/Physical.lean#L38) |
| [P2 · Shape of the local isola](https://github.com/DZHResearch/HPTBW-formalization/blob/p2/README.md) | At p = 2 the branches form a closed curve that approaches an ellipse after rescaling. | [View proof](https://github.com/DZHResearch/HPTBW-formalization/blob/6f987fe91bf463c9b458a787bea03087a34e3752/HPTBW/P2.lean#L63) |
| [P3 · Quintic instability](https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.md) | Counterexample. Growth persists at fifth order when the cubic coupling vanishes for p = 3. | [Counterexample](https://github.com/DZHResearch/HPTBW-formalization/blob/0656f903e8fa8d4c4fc4e40b146f3a748cf0ea9e/HPTBW/P3Correspondence.lean#L106) |
| [P4 · Higher orders](https://github.com/DZHResearch/HPTBW-formalization/blob/p4/README.md) | For fixed p ≥ 4, order p holds outside finitely many depths. One p = 4 case has order six. | [General](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L44) · [Sixth](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L58) |
| [P5 · Collision wavenumber](https://github.com/DZHResearch/HPTBW-formalization/blob/p5/README.md) | At fixed positive depth the magnitude grows quadratically with the mode gap. | [View proof](https://github.com/DZHResearch/HPTBW-formalization/blob/670a6dcb2c9906605c3c2bcd13bd38d490690f0e/HPTBW/P5.lean#L50) |

## Analyticity assumptions

| Topic | Result | Lean 4 proof |
| --- | --- | --- |
| [A1 · Normalized eigenpairs](https://github.com/DZHResearch/HPTBW-formalization/blob/a1/README.md) | At p = 2 analytic selection along interior analytic paths can fail when extended across an endpoint. | [View proof](https://github.com/DZHResearch/HPTBW-formalization/blob/7baf22b59ba0b5ed845b7cee3c7b38695fc309ae/HPTBW/A1.lean#L110) |
| [A2 · Floquet exponent](https://github.com/DZHResearch/HPTBW-formalization/blob/a2/README.md) | Analytic paths cover the local p = 2 unstable interval and track both endpoints and peak growth. | [View proof](https://github.com/DZHResearch/HPTBW-formalization/blob/dcee0818945c1d31e7d7fdf57b206b209c180ea9/HPTBW/A2.lean#L26) |
| [A3 · Branches for p = 3](https://github.com/DZHResearch/HPTBW-formalization/blob/a3/README.md) | Both eigenpairs extend analytically along the constructed family of paths at every positive depth. | [View proof](https://github.com/DZHResearch/HPTBW-formalization/blob/e73bf63f07249a202faa8e201c8c12ca0887346c/HPTBW/A3.lean#L105) |

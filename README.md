# High-Frequency Instabilities of HPT–BW Stokes Waves

[![Zenodo DOI: 10.5281/zenodo.25653234](https://zenodo.org/badge/DOI/10.5281/zenodo.25653234.svg)](https://doi.org/10.5281/zenodo.25653234)

[简体中文](README.zh-CN.md) · [Paper excerpts](docs/PaperAlignment.md) · [Read annotated PDF](https://dzhresearch.github.io/HPTBW-formalization/docs/CDT-2021-annotated.pdf) · [Download PDF](https://github.com/DZHResearch/HPTBW-formalization/raw/refs/heads/main/docs/CDT-2021-annotated.pdf) · [P1 proof guide](docs/README.md) · [Verification](verification/README.md) · [Source guide](HPTBW/README.md)

This Lean 4 project studies high-frequency spectral instabilities of small-amplitude periodic HPT–BW Stokes waves. It gives proofs and counterexamples for five questions and examines three analyticity assumptions from the following paper.

> **[High-Frequency Instabilities of a Boussinesq–Whitham System: A Perturbative Approach](https://doi.org/10.3390/fluids6040136)**<br>
> Ryan Creedon, Bernard Deconinck & Olga Trichtchenko · *Fluids* **6** (2021), 136

## Main results

Here $p$ denotes the Fourier mode gap. P1–P4 concern the local Bloch point spectrum near collisions. P5 concerns the zero-amplitude collision equation.

<table>
  <thead>
    <tr>
      <th>Topic</th>
      <th>Result</th>
      <th width="200">Lean 4 proof</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/main/docs/P1.md">P1 · Quadratic instability</a></td>
      <td>For every positive wavenumber, the <i>p</i> = 2 growth rate has a strictly positive quadratic coefficient.</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/68aa8284361d2cfbbe456004fbcbbb76548a99f8/Physical.lean#L38">View proof</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Amain"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=main" alt="P1 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/p2/README.md">P2 · Shape of the local isola</a></td>
      <td>For <i>p</i> = 2, the two local branches form a closed curve that approaches an ellipse after rescaling.</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/6f987fe91bf463c9b458a787bea03087a34e3752/HPTBW/P2.lean#L63">View proof</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap2"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p2" alt="P2 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.md">P3 · Quintic instability</a></td>
      <td><strong>Counterexample.</strong> At the critical depth where cubic coupling vanishes, fifth-order growth persists for <i>p</i> = 3.</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/0656f903e8fa8d4c4fc4e40b146f3a748cf0ea9e/HPTBW/P3Correspondence.lean#L106">Counterexample</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap3"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p3" alt="P3 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/p4/README.md">P4 · Higher orders</a></td>
      <td>For fixed <i>p</i> ≥ 4, peak growth has order <i>p</i> outside finitely many depths. One <i>p</i> = 4 case has order six.</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L44">General</a> · <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L58">Sixth</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap4"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p4" alt="P4 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/p5/README.md">P5 · Collision wavenumber</a></td>
      <td>At fixed positive depth, the absolute collision wavenumber has a three-term asymptotic expansion with a quadratic leading term.</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/670a6dcb2c9906605c3c2bcd13bd38d490690f0e/HPTBW/P5.lean#L50">View proof</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap5"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p5" alt="P5 Lean verification"></a>
      </td>
    </tr>
  </tbody>
</table>

## Analyticity assumptions

<table>
  <thead>
    <tr>
      <th>Topic</th>
      <th>Result</th>
      <th width="200">Lean 4 proof</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/a1/README.md">A1 · Normalized eigenpairs</a></td>
      <td>For <i>p</i> = 2, analytic selection of normalized eigenpairs along interior analytic paths can fail across an endpoint.</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/7baf22b59ba0b5ed845b7cee3c7b38695fc309ae/HPTBW/A1.lean#L110">View proof</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa1"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=a1" alt="A1 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/a2/README.md">A2 · Floquet exponent</a></td>
      <td>Analytic paths cover the local <i>p</i> = 2 instability interval and track both endpoints and peak growth.</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/dcee0818945c1d31e7d7fdf57b206b209c180ea9/HPTBW/A2.lean#L26">View proof</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa2"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=a2" alt="A2 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/a3/README.md">A3 · Branches for p = 3</a></td>
      <td>For <i>p</i> = 3, both eigenpairs extend analytically along the constructed family of paths at every positive depth.</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/e73bf63f07249a202faa8e201c8c12ca0887346c/HPTBW/A3.lean#L105">View proof</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa3"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=a3" alt="A3 Lean verification"></a>
      </td>
    </tr>
  </tbody>
</table>

## Build and verification

Use `main` for P1 and the corresponding lowercase branch for each other result (for example, `p4`). Run the following commands at the root of the selected branch.

```sh
lake exe cache get
lake build
```

[Theorem axiom audit](verification/TheoremAudit.lean) · See each branch’s workflow summary for per-theorem dependencies.

Each Lean verification badge links to the runs for its branch. On `main`, use `import HPTBW` and start with the [periodic-wave theorem](HPTBW/Physical.lean#L46).

## Citation

To cite the complete Lean proofs for P1–P5 and A1–A3, use the archived version below.

> Dai, Z. (2026). *High-Frequency Instabilities of HPT–BW Stokes Waves: Lean 4 Proofs for P1–P5 and A1–A3* (Version 2026.12.26) [Computer software]. Zenodo. [https://doi.org/10.5281/zenodo.25653234](https://doi.org/10.5281/zenodo.25653234)

For a specific proof, include its label, branch and commit from the archive’s `manifest.json`.

[Citation metadata](CITATION.cff) · [DOI for all versions](https://doi.org/10.5281/zenodo.25653233)

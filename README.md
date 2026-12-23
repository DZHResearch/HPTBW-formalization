# HPT–BW Stokes waves: high-frequency instability and collision wavenumbers

[简体中文](README.zh-CN.md) · [Paper](https://doi.org/10.3390/fluids6040136) · [Annotated paper (PDF)](docs/CDT-2021-annotated.pdf) · [P1 proof guide](docs/README.md) · [Reproduction](#reproduction)

In the downloaded PDF, select A1–A3 or P1–P5 on page 1 to jump to the relevant passage. Select a margin ID to return. The project added the IDs and annotations. The article and annotations are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

**P1 is proved. P3 has a counterexample. P4 has an order-p bound and a sixth-order exception.** The table connects the original statements of Creedon, Deconinck and Trichtchenko (2021) to the Lean 4 results. P2 and P5 record a perturbative result and a prediction. A1–A3 track the authors’ analyticity assumptions.

Here p is the Fourier mode gap, ε is the first cosine coefficient and α is the dimensionless depth. Each page link opens the paper. The Lean column links to the theorem or the part proved so far. P1 retains the paper’s spelling *wavenumer*.

<table>
<thead>
  <tr>
    <th valign="top">ID</th>
    <th valign="top">Type</th>
    <th valign="top" width="360">Paper and location</th>
    <th valign="top" width="230">Result</th>
    <th valign="top" width="132">Lean</th>
    <th valign="top">GitHub</th>
  </tr>
</thead>
<tbody>
  <tr>
    <td valign="top"><strong>P1</strong></td>
    <td valign="top">Conjecture</td>
    <td valign="top"><a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10">p. 10, after (49)</a><br>“We conjecture that HPT–BW Stokes waves of any wavenumer experience a p = 2 high-frequency instability at O(ε²).”</td>
    <td valign="top">Every positive wavenumber gives quadratic growth at p = 2.</td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/46165d8e564e2228c76db4ddffabf120197a6834/Physical.lean#L38">Proved</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/actions/runs/51379627833">CI passing</a></td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/commit/46165d8e564e2228c76db4ddffabf120197a6834">Uploaded</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/tree/p4">p4</a></td>
  </tr>
  <tr>
    <td valign="top"><strong>P2</strong></td>
    <td valign="top">Perturbative result</td>
    <td valign="top"><a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10">p. 10, below Fig. 3</a><br>“For μ₂ ∈ (M<sub>2,−</sub>, M<sub>2,+</sub>), a quick calculation shows that (46) parameterizes an ellipse asymptotic to the numerically observed p = 2 high-frequency isola (Figure 4).”</td>
    <td valign="top">The p = 2 isola approaches an ellipse. Both endpoints and the maximum growth rate are controlled.</td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/46165d8e564e2228c76db4ddffabf120197a6834/HPTBW/P2.lean#L63">Proved</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/actions/runs/51377441908">CI passing</a></td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/commit/46165d8e564e2228c76db4ddffabf120197a6834">Uploaded</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/tree/p2">p2</a></td>
  </tr>
  <tr>
    <td valign="top"><strong>P3</strong></td>
    <td valign="top">Conjecture</td>
    <td valign="top"><a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12">p. 12, after (53)</a><br>“We conjecture that HPT–BW Stokes waves with α = 1.1862... do not have a p = 3 instability, even beyond O(ε³).”</td>
    <td valign="top">The exact zero of the cubic coupling still admits a growing mode at order five.</td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/46165d8e564e2228c76db4ddffabf120197a6834/HPTBW/P3Signed.lean#L121">Disproved</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/actions/runs/51376180740">CI passing</a></td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/commit/46165d8e564e2228c76db4ddffabf120197a6834">Uploaded</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/tree/p4">p4</a></td>
  </tr>
  <tr>
    <td valign="top"><strong>P4</strong></td>
    <td valign="top">Conjecture</td>
    <td valign="top"><a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=18">p. 18, §6, ¶2</a><br>“We conjecture that this method yields the first real-component correction of the isola at O(ε<sup>p</sup>), similar to the cases p = 2 and p = 3.”</td>
    <td valign="top">For each fixed p ≥ 4, the width and maximum growth have order p outside finitely many depths. One p = 4 isola opens at order six.</td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/46165d8e564e2228c76db4ddffabf120197a6834/HPTBW/ArcMain.lean#L44">Bound and exception proved</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/actions/runs/51376180564">CI status</a></td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/commit/46165d8e564e2228c76db4ddffabf120197a6834">Verified commit</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/tree/p4">p4</a></td>
  </tr>
  <tr>
    <td valign="top"><strong>P5</strong></td>
    <td valign="top">Prediction</td>
    <td valign="top"><a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=21">p. 21, Lemma A3, item 2</a><br>“Formal arguments suggest quadratic growth in this limit.”</td>
    <td valign="top">At fixed positive depth parameter, the absolute collision wavenumber grows quadratically with the mode gap. The proof gives three terms.</td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/e58e418cdec483e4c283a7c42de47485666e890d/HPTBW/P5.lean#L50">Proved</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/actions/runs/51376181770">CI passing</a></td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/commit/e58e418cdec483e4c283a7c42de47485666e890d">Verified commit</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/tree/p5">p5</a></td>
  </tr>
  <tr>
    <td valign="top"><strong>A1</strong></td>
    <td valign="top">Assumption</td>
    <td valign="top"><a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7">p. 7, before (26)</a><br>“As &#124;ε&#124; increases, we assume the spectral data vary analytically [24] with ε:”</td>
    <td valign="top">An analyticity criterion for normalized p = 2 eigenpairs covers fixed exponents and fixed quadratic coefficients. Analyticity can fail along paths crossing the band edges.</td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/b0883fbef2e31ce92cfcee8e6d06bce224a4fcf4/HPTBW/A1.lean#L110">Criterion proved</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/actions/runs/51376180937">CI passing</a></td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/commit/b0883fbef2e31ce92cfcee8e6d06bce224a4fcf4">Verified commit</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/tree/a1">a1</a></td>
  </tr>
  <tr>
    <td valign="top"><strong>A2</strong></td>
    <td valign="top">Assumption</td>
    <td valign="top"><a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7">p. 7, before (30)</a><br>“To account for this dependence, we formally assume that the Floquet exponent depends analytically on ε as well:”</td>
    <td valign="top">Analytic Floquet paths cover the full local p = 2 unstable band, both endpoints and its unique maximum growth point.</td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/d33e6a4bc82a0eeb18b834689628ccc367ae4352/HPTBW/A2.lean#L26">Proved</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/actions/runs/51376182992">CI status</a></td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/commit/d33e6a4bc82a0eeb18b834689628ccc367ae4352">Verified commit</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/tree/a2">a2</a></td>
  </tr>
  <tr>
    <td valign="top"><strong>A3</strong></td>
    <td valign="top">Assumption</td>
    <td valign="top"><a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12">p. 12, §5, ¶1</a><br>“We assume these data and the Floquet exponent vary analytically with ε.”</td>
    <td valign="top">For each positive depth, two normalized p = 3 eigenpairs are analytic at zero amplitude along the constructed Floquet path family.</td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/9a2cc25c505276645d3af37c2709ccd2244f8f15/HPTBW/A3.lean#L105">Proved for the path family</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/actions/runs/51376181024">CI status</a></td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/commit/9a2cc25c505276645d3af37c2709ccd2244f8f15">Verified commit</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/tree/a3">a3</a></td>
  </tr>
</tbody>
</table>

## Scope of P4 and P5

**P4** The [order-by-order compatibility test](https://github.com/DZHResearch/HPTBW-formalization/blob/46165d8e564e2228c76db4ddffabf120197a6834/HPTBW/ArcSolvability.lean#L81) identifies the highest-harmonic projection for one incoming column with the coupling of the original operator. The target residual vanishes below order p. The maximum local growth is O(ε<sup>p</sup>) at every positive depth. At one fixed depth, [the quartic coupling vanishes and both width and growth start at order six](https://github.com/DZHResearch/HPTBW-formalization/blob/46165d8e564e2228c76db4ddffabf120197a6834/HPTBW/ArcMain.lean#L58). Thus the order-p coefficient can vanish at exceptional depths even when an isola exists. The paper does not specify a complete algorithm for general p.

**P5** For fixed α > 0, the [collision wavenumber](https://github.com/DZHResearch/HPTBW-formalization/blob/e58e418cdec483e4c283a7c42de47485666e890d/docs/P5.md) has the following expansion as the absolute integer gap tends to infinity.

```math
|k(p;\alpha)|=\frac{\tanh\alpha}{4}p^2+\frac{|p|}{2}+\frac{1}{4\tanh\alpha}+o(1).
```

## Branches and verification

- [main](https://github.com/DZHResearch/HPTBW-formalization/tree/main) contains the P1 release and this index. The reproduction commands below apply to P1.
- [p4](https://github.com/DZHResearch/HPTBW-formalization/tree/p4) includes the [joint P1–P4 audit](https://github.com/DZHResearch/HPTBW-formalization/blob/46165d8e564e2228c76db4ddffabf120197a6834/research/checkpoints/09-unified.md) and [closed arcs and compatibility](https://github.com/DZHResearch/HPTBW-formalization/blob/46165d8e564e2228c76db4ddffabf120197a6834/research/checkpoints/11-arcs.md). The latter audit checked 58 declarations and replayed 16,609 constants in 216 modules with zero skips.
- [p5](https://github.com/DZHResearch/HPTBW-formalization/tree/p5) branches from the joint audit. The [P5 audit](https://github.com/DZHResearch/HPTBW-formalization/blob/e58e418cdec483e4c283a7c42de47485666e890d/research/checkpoints/10-p5.md) checked 17 declarations and replayed 225 constants in 13 modules with zero skips.

## A1–A3 verification

- **A1**　103 project modules, 1,899 constants replayed, zero skips. [Audit](https://github.com/DZHResearch/HPTBW-formalization/blob/b0883fbef2e31ce92cfcee8e6d06bce224a4fcf4/research/checkpoints/14-a1.md)
- **A2**　96 project modules, 1,721 constants replayed, zero skips. [Audit](https://github.com/DZHResearch/HPTBW-formalization/blob/d33e6a4bc82a0eeb18b834689628ccc367ae4352/research/checkpoints/12-a2.md)
- **A3**　127 project modules, 7,728 constants replayed, zero skips. [Audit](https://github.com/DZHResearch/HPTBW-formalization/blob/9a2cc25c505276645d3af37c2709ccd2244f8f15/research/checkpoints/13-a3.md)

## P1 proof and reproduction

[![Lean verification](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Amain)

For every positive wavenumber and depth, sufficiently small right-traveling HPT–Boussinesq–Whitham Stokes waves in the class below admit an exponentially growing perturbation. **The growth rate is quadratic in wave amplitude.** The P1 release proves this in Lean 4.

### The P1 conjecture

At zero amplitude, two Fourier modes whose indices differ by $`p=2`$ share a nonzero imaginary eigenvalue. Does the collision produce instability at every wavenumber? Creedon, Deconinck and Trichtchenko conjectured that it does, based on numerical evidence for the sign of the coupling coefficient [in §4 after equation (49)](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10).

### P1 theorem

Fix $`\kappa>0`$ and $`h_0>0`$, and set $`\alpha=\kappa h_0`$. The [periodic theorem](Physical.lean#L38) establishes existence of a smooth, real, even, right-traveling branch with both integration constants zero. The instability holds on **every** such branch for all sufficiently small nonzero amplitudes of either sign. The threshold may depend on the branch and on $`\alpha`$.

At the same Bloch parameter $`\mu=\mu_0+\nu\varepsilon^2`$, the [two analytic eigenvalue branches](Physical.lean#L70) satisfy

```math
\mathrm{Re}\,\lambda_\pm(\varepsilon)
= \pm C(\alpha)\varepsilon^2 + O_\alpha(\varepsilon^4),
\qquad C(\alpha)>0.
```

One mode grows and the other decays. Their common limit is nonzero and purely imaginary. The time scale is that of equation (8) in the paper. The conclusion concerns the linear Bloch problem (19)–(20). The full instability curve, a global spectral decomposition on the real line and nonlinear instability remain outside its scope.

### How the proof works

1. [Translate the wave equations](Physical.lean#L15) and [Bloch eigenproblem](HPTBW/PhysicalPDE.lean) into Fourier coefficients.
2. [Eliminate the nonresonant modes](HPTBW/Schur.lean) by inverting the complementary operator. This gives a two-dimensional system while retaining the contribution of every integer mode.
3. [Prove the coupling terms have opposite signs](HPTBW/Harmonic.lean#L146) for every positive depth parameter. [Reconstruct the growing mode](Physical.lean#L38) from the Fourier solution.

The [proof guide](docs/README.md) connects each step to its Lean declaration, the [Chinese derivation](docs/Proof.md) and the [paper comparison](docs/Alignment.md).

### P1 verification

| Check | Recorded result |
| --- | --- |
| [Build](verification/evidence/build.txt) | Lean and Mathlib v4.36.0 |
| [Axiom audit](verification/evidence/audit.txt) | 87 declarations using only `propext`, `Classical.choice` and `Quot.sound` |
| [Project kernel replay](verification/audits/six-steps/evidence/replay.txt) | 74 modules, 1,427 constants, 0 skipped |

Replay uses precompiled external dependencies, including Mathlib. See [verification scope and commands](verification/README.md).

### Reproduction

Install [Elan](https://github.com/leanprover/elan) and run from the repository root.

```sh
lake exe cache get
lake build
lake env lean verification/Audit.lean
```

For the main theorem and its imports alone, use `lake build Physical`. The [repository guide](docs/README.md) also links to the [Fourier theorem](Conjecture.lean), [research history](research/README.md) and [v0.2.0 record](FREEZE.md).

## Citation

Cite this [repository](https://github.com/DZHResearch/HPTBW-formalization) with the commit or tag you checked. The original conjecture appeared in the following paper.

Ryan Creedon, Bernard Deconinck and Olga Trichtchenko (2021). [High-Frequency Instabilities of a Boussinesq–Whitham System: A Perturbative Approach](https://doi.org/10.3390/fluids6040136). *Fluids* **6**(4), 136.

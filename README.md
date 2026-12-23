# High-frequency instability of HPT–BW Stokes waves

**A3 · Analytic spectral data for gap three.** At every positive depth the two normalized eigenpairs and the moving Floquet exponent admit analytic continuations along a family of paths through the collision. [Lean theorem](HPTBW/A3.lean#L105) · [Proof and scope](docs/A3.md) · [Checks](research/checkpoints/13-a3.md)

[![Lean verification](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=a3)](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa3)

[简体中文](README.zh-CN.md) · [Main theorem](Physical.lean#L38) · [Proof guide](docs/README.md) · [Reproduction](#reproduction) · [Verification](verification/README.md)

For every positive wavenumber and depth, sufficiently small right-traveling HPT–Boussinesq–Whitham Stokes waves in the class below admit an exponentially growing perturbation. **The growth rate is quadratic in wave amplitude.** This repository proves the result in Lean 4.

This branch also covers [the isolated cubic zero](docs/P3Signed.md), [higher gaps and a sixth-order exception](docs/P4.md), and [joint verification](research/checkpoints/09-unified.md).

## The conjecture

At zero amplitude, two Fourier modes whose indices differ by $`p=2`$ share a nonzero imaginary eigenvalue. Does the collision produce instability at every wavenumber? Creedon, Deconinck and Trichtchenko conjectured that it does, based on numerical evidence for the sign of the coupling coefficient [in §4 after equation (49)](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10).

## Main result

Fix $`\kappa>0`$ and $`h_0>0`$, and set $`\alpha=\kappa h_0`$. The [periodic theorem](Physical.lean#L38) establishes existence of a smooth, real, even, right-traveling branch with both integration constants zero. The instability holds on **every** such branch for all sufficiently small nonzero amplitudes of either sign. The threshold may depend on the branch and on $`\alpha`$.

At the same Bloch parameter $`\mu=\mu_0+\nu\varepsilon^2`$, the [two analytic eigenvalue branches](Physical.lean#L70) satisfy

```math
\mathrm{Re}\,\lambda_\pm(\varepsilon)
= \pm C(\alpha)\varepsilon^2 + O_\alpha(\varepsilon^4),
\qquad C(\alpha)>0.
```

One mode grows and the other decays. Their common limit is nonzero and purely imaginary. The time scale is that of equation (8) in the paper. P1 concerns the linear Bloch problem (19)–(20). Global spectral decomposition on the real line and nonlinear instability remain outside its scope.

## P2 · Local high-frequency isola

[The independent P2 theorem](HPTBW/P2.lean) characterizes all periodic Bloch eigenvalues in a fixed spectral disk for a window of Floquet exponents of width proportional to the squared amplitude. Two continuous injective arcs meet only at the two endpoints. After rescaling, they approach a nondegenerate ellipse. The theorem also gives the asymptotic growth rate and location of every maximizer on this isola. See the [precise statement](HPTBW/P2Statement.lean) and [proof guide in Chinese](docs/P2.md). The original P1 proofs are unchanged.

## How the proof works

1. [Translate the wave equations](Physical.lean#L15) and [Bloch eigenproblem](HPTBW/PhysicalPDE.lean) into Fourier coefficients.
2. [Eliminate the nonresonant modes](HPTBW/Schur.lean) by inverting the complementary operator. This gives a two-dimensional system while retaining the contribution of every integer mode.
3. [Prove the coupling terms have opposite signs](HPTBW/Harmonic.lean#L146) for every positive depth parameter. [Reconstruct the growing mode](Physical.lean#L38) from the Fourier solution.

The [proof guide](docs/README.md) connects each step to its Lean declaration, the [Chinese derivation](docs/Proof.md) and the [paper comparison](docs/Alignment.md).

## Verification

For P2 see the [separate verification record](research/checkpoints/05-isola.md). The following table records the earlier P1 release.

| Check | Recorded result |
| --- | --- |
| [Build](verification/evidence/build.txt) | Lean and Mathlib v4.36.0 |
| [Axiom audit](verification/evidence/audit.txt) | 87 declarations using only `propext`, `Classical.choice` and `Quot.sound` |
| [Project kernel replay](verification/audits/six-steps/evidence/replay.txt) | 74 modules, 1,427 constants, 0 skipped |

Replay uses precompiled external dependencies, including Mathlib. See [verification scope and commands](verification/README.md).

## Reproduction

Install [Elan](https://github.com/leanprover/elan) and run from the repository root.

```sh
lake exe cache get
lake build
lake env lean verification/Audit.lean
lake env lean verification/P2Audit.lean
```

For the main theorem and its imports alone, use `lake build Physical`. The [repository guide](docs/README.md) also links to the [Fourier theorem](Conjecture.lean), [research history](research/README.md) and [v0.2.0 record](FREEZE.md).

## Citation

Cite this [repository](https://github.com/daizhouhao/HPTBW-formalization) with the commit or tag you checked. The original conjecture appeared in the following paper.

Ryan Creedon, Bernard Deconinck and Olga Trichtchenko (2021). [High-Frequency Instabilities of a Boussinesq–Whitham System: A Perturbative Approach](https://doi.org/10.3390/fluids6040136). *Fluids* **6**(4), 136.

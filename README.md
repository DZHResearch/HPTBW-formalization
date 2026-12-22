# High-frequency instability of HPT–BW Stokes waves

For every positive wavenumber, a sufficiently small, nonzero HPT–BW Stokes wave admits a perturbation that grows exponentially in time. Its growth rate is quadratic in the wave amplitude. This repository gives a Lean 4 proof for the right-traveling waves studied by Creedon, Deconinck and Trichtchenko (2021).

**[Main theorem](Physical.lean#L38)** · [Spectral branches](Physical.lean#L70) · [Verification record](evidence/README.md) · [Reproduce the proof](#reproduction)

[中文数学证明](docs/Proof.md) · [原论文与 Lean 逐项对照](docs/Alignment.md)

## The problem

At zero amplitude, two Fourier modes whose indices differ by $`p=2`$ share a nonzero imaginary eigenvalue. As the amplitude increases from zero, can this collision produce an unstable eigenvalue at **every** wavenumber?

In [§4, immediately after equation (49)](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10), the authors reported numerical evidence that the coupling coefficient stays positive. They conjectured that the instability occurs at second order for all wavenumbers.

## The result

Fix a wavenumber $`\kappa>0`$ and depth $`h_0>0`$, and set $`\alpha=\kappa h_0`$. Consider smooth, real, even, right-traveling waves with both integration constants set to zero. The [main theorem](Physical.lean#L38) establishes existence of such a branch and proves instability on every such small branch.

For all sufficiently small nonzero amplitudes $`\varepsilon`$ of either sign, the [two spectral branches](Physical.lean#L70) share a Bloch parameter $`\mu=\mu_0+\nu\varepsilon^2`$. Their real parts satisfy

```math
\mathrm{Re}\,\lambda_\pm(\varepsilon)
= \pm C(\alpha)\varepsilon^2 + O_\alpha(\varepsilon^4),
\qquad C(\alpha)>0.
```

One perturbation grows and the other decays. Both eigenvalues approach the same nonzero imaginary limit, which separates this instability from one near the origin. The amplitude threshold can depend on the branch and on $`\alpha`$.

The proof uses the nondimensional equations (8)–(12) and the Bloch criterion (19)–(20) of the [original paper](https://doi.org/10.3390/fluids6040136). Its scope excludes a global spectral decomposition on the real line, a description of the entire instability curve, and nonlinear instability.

## Inside the proof

1. **Pass to Fourier coefficients.** [Branch equivalence](Physical.lean#L15) translates the periodic wave equations. The [Sobolev characterization](HPTBW/Weak.lean) and [operator identities](HPTBW/Operator.lean) put the Bloch eigenproblem in the same representation.
2. **Isolate the two colliding modes.** The proof keeps every integer mode. Inverting the operator on the complementary space reduces the eigenvalue problem to a two-dimensional system.
3. **Prove strict growth.** An algebraic sign argument gives a positive growth coefficient for every $`\alpha>0`$. The [Fourier theorem](Conjecture.lean) yields the unstable branch. [Eigenvalue equivalence](HPTBW/PhysicalPDE.lean) then recovers a nonzero periodic $`H^1`$ eigenfunction and the main theorem gives its time evolution.

## Verification

The [build log](evidence/build.txt) records successful builds. The [axiom audit](evidence/audit.txt) checked 87 declarations, including both main theorems, against the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.

The [recorded kernel replay](evidence/replay.txt) checked `Physical` against its imports. It did not replay all of Mathlib from scratch. The [paper comparison](docs/Alignment.md) explains how the formal definitions correspond to the paper.

## Reproduction

Install [Elan](https://github.com/leanprover/elan) and run these commands from the repository root. The project pins Lean and Mathlib to v4.36.0.

```sh
lake exe cache get
lake build
lake env lean verification/Audit.lean
```

For the main theorem and its dependencies alone, use `lake build Physical` in place of `lake build`.

<details>
<summary>Inspect the theorem and its assumptions in Lean</summary>

```lean
import Physical

#print HPTBW.Physical.Stokes
#print HPTBW.Physical.MatrixEigen
#check HPTBW.Physical.any_wavenumber
#print axioms HPTBW.Physical.any_wavenumber
```

</details>

<details>
<summary>Check the axiom report and replay the proof</summary>

The [audit script](verification/check_axioms.py) requires only the Python standard library. The second command replays the entry module against its imports.

```sh
lake env python verification/check_axioms.py
lake env leanchecker --verbose Physical
```

To include the imported environment, run `lake env leanchecker --fresh --verbose Physical`. This requires more resources.

</details>

## Reference

Ryan Creedon, Bernard Deconinck and Olga Trichtchenko (2021). [High-Frequency Instabilities of a Boussinesq–Whitham System: A Perturbative Approach](https://doi.org/10.3390/fluids6040136). *Fluids* **6**(4), 136.

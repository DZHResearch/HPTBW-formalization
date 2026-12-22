# High-frequency instability of HPT–BW Stokes waves

[中文逐项核查](docs/Alignment.md) · [数学证明稿](docs/Proof.md) · [Verification](evidence/README.md)

This Lean 4 project proves the $p=2$ instability conjecture stated after (49) in [Creedon, Deconinck and Trichtchenko, *Fluids* **6** (2021), 136](https://doi.org/10.3390/fluids6040136). The [main theorem](Physical.lean#L38) starts with the **periodic differential equations** in [§2, (8)–(12)](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=4) and returns a solution of the [Bloch eigenproblem (19)–(20)](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=5) with positive growth.

Fix any $\kappa,h_0>0$ and put $\alpha=\kappa h_0$. Small, smooth, real even right-traveling Stokes waves exist with both integration constants zero. For every such branch and all sufficiently small positive or negative nonzero amplitudes, two distinct modes with index difference two give a nonzero collision at zero amplitude, from which an unstable eigenvalue emerges. In the nondimensional time of (8),

$$
\mu=\mu_0+\nu\varepsilon^2,\quad
\Lambda\to\lambda_0\ne0,\quad
\frac{\operatorname{Re}\Lambda}{\varepsilon^2}\to C>0,\quad
\operatorname{Re}\Lambda\ge C\varepsilon^2/2 .
$$

The witness includes a nonzero periodic $H^1$ pair and a solution of the time-dependent linearized equations on the same Bloch fibre. Its envelope norm grows by the factor $\exp(t\operatorname{Re}\Lambda)$. The amplitude threshold may depend on the depth parameter and the branch.

## Where to start

| Lean declaration in `HPTBW.Physical` | Result |
| --- | --- |
| [`Stokes`](HPTBW/EquationEight.lean) | Classical steady equations, normalized first harmonic and smallness in the uniform norm. |
| [`branch_equivalence`](Physical.lean#L15) | A periodic branch is equivalent to a locally matching solution of the all-mode Fourier problem. |
| [`sobolev_L_iff`](HPTBW/Weak.lean) | The weak derivative defined by periodic integration by parts is equivalent to the weighted square-sum condition. |
| [`action_iff` and `matrix_iff`](HPTBW/Operator.lean) | Equality of the two operator representations for arbitrary domain inputs, and equivalence of their eigenproblems. |
| [`spectrum_iff`](HPTBW/PhysicalPDE.lean) | Eigenvalue equivalence for the first variations of the physical fluxes. |
| [`any_wavenumber`](Physical.lean#L38) | Existence, collision modes, quadratic growth, the matrix eigenproblem and time evolution. |
| [`spectral_pair`](Physical.lean#L70) | Two locally even, real-analytic curves with a common fourth-order complex error bound. |

The [Fourier theorem](Conjecture.lean) is an intermediate result. The proof retains every integer mode, with a two-dimensional reduction after inversion on the complement. The conclusion is spectral instability in the sense of §3. Global spectral decomposition on the real line, the complete isola and nonlinear instability are outside this claim.

## Reproduction

Install [Elan](https://github.com/leanprover/elan). The toolchain and Mathlib are pinned to v4.36.0. Run the following from the repository root.

```sh
lake exe cache get
lake build
lake env lean verification/Audit.lean
```

To build just the entry point and its imports, run `lake build Physical`. In a separate file, inspect the statement and transitive axioms with

```lean
import Physical

#print HPTBW.Physical.Stokes
#print HPTBW.Physical.MatrixEigen
#check HPTBW.Physical.any_wavenumber
#print axioms HPTBW.Physical.any_wavenumber
```

The [audit script](verification/check_axioms.py) uses the Python standard library. The second command replays the entry module against its imports using Lean's kernel.

```sh
lake env python verification/check_axioms.py
lake env leanchecker --verbose Physical
```

A more expensive replay including the imported environment is available with `lake env leanchecker --fresh --verbose Physical`. See the [verification record](evidence/README.md) for the scope of the executed checks.

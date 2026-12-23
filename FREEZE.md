# HPTBW v0.2.0

[Original snapshot](https://github.com/DZHResearch/HPTBW-formalization/tree/f46a7deb9791dc8356cdfa702db4cd327e941a0d) · [Current guide](docs/README.md)

The links below follow the current directory layout. Use the original snapshot for the historical file paths and checksums.

- [Periodic-function theorem](Physical.lean) and [Fourier theorem](Conjecture.lean)
- [Main text](docs/Proof.md) · [Review derivation](verification/audits/review/Proof.md) and [PDF](verification/audits/review/Proof.pdf)
- [Reverse audit](verification/audits/review/PROOF_AUDIT.md) and [six-step audit](verification/audits/six-steps/PROOF_AUDIT.md)
- [Kernel replay](verification/audits/six-steps/evidence/replay.txt) covers 74 project modules and 1,427 constants with pinned, precompiled external imports. The replay scope excludes rebuilding or replaying Mathlib.
- [Build and axiom results](verification/evidence/README.md) record a successful build and 87 audited declarations.
- [Lean toolchain](lean-toolchain), [Lake lockfile](lake-manifest.json), and [optional symbolic-check requirements](verification/requirements.txt) pin the verification environment.

The local dependency archive contains source exports for all nine Lake dependencies at their locked commits. Extract the inner ZIPs under the project's `.lake/packages` directory for source inspection. The standard online build uses the manifest as described in [README](https://github.com/DZHResearch/HPTBW-formalization/blob/d3d1a7a8d0475ba1ab8ce215e9f13eafabfbadea/README.md#reproduction). The dependency archive contains sources and does not include the platform-specific Lean binaries or compiled caches.

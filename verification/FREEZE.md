# HPTBW v0.2.0

[Original snapshot](https://github.com/daizhouhao/HPTBW-formalization/tree/f46a7deb9791dc8356cdfa702db4cd327e941a0d) · [Current guide](../docs/README.md)

The links below follow the current directory layout. Use the original snapshot for the historical file paths and checksums.

- [Periodic-function theorem](../HPTBW/Physical.lean) and [Fourier theorem](../HPTBW/Instability/Quadratic/Conjecture.lean)
- [Main text](../docs/Proof.md) · [Review derivation](audits/review/Proof.md) and [PDF](https://dzhresearch.github.io/HPTBW-formalization/verification/audits/review/Proof.pdf)
- [Reverse audit](audits/review/PROOF_AUDIT.md) and [six-step audit](audits/six-steps/PROOF_AUDIT.md)
- [Kernel replay](audits/six-steps/evidence/replay.txt) covers 74 project modules and 1,427 constants with pinned, precompiled external imports. The replay scope excludes rebuilding or replaying Mathlib.
- [Build and axiom results](evidence/README.md) record a successful build and 87 audited declarations.
- [Lean toolchain](../lean-toolchain), [Lake lockfile](../lake-manifest.json), and [optional symbolic-check requirements](requirements.txt) pin the verification environment.

The local dependency archive contains source exports for all nine Lake dependencies at their locked commits. Extract the inner ZIPs under the project's `.lake/packages` directory for source inspection. The standard online build uses the manifest as described in [README](https://github.com/DZHResearch/HPTBW-formalization/blob/b91164930d7b0740e1737558311fcdc68c8efeb8/README.md#reproduction). The dependency archive contains sources and does not include the platform-specific Lean binaries or compiled caches.

# Proof guide · 证明导读

[English](../README.md) · [中文首页](../README.zh-CN.md) · [Verification](../verification/README.md)

Start with [Physical.any_wavenumber](../HPTBW/Physical.lean#L46) for the periodic problem. [Physical.spectral_pair](../HPTBW/Physical.lean#L78) gives the stronger two-branch expansion. The [paper comparison](Alignment.md) relates the hypotheses to the original equation numbers.

## From the wave to the growing mode

| Question | Mathematical argument | Lean source |
| --- | --- | --- |
| Which modes collide? | [§1 · 结论及记号](Proof.md#1-结论及记号) | [Resonance](../HPTBW/Foundations/Resonance.lean) · [Collision](../HPTBW/Foundations/Collision.lean) |
| Why does the result cover every small branch? | [§2 · 局部行波与谐波系数](Proof.md#2-局部行波与谐波系数) | [Existence](../HPTBW/Stokes/Existence.lean) · [Uniqueness](../HPTBW/Stokes/Uniqueness.lean) |
| How are all other modes eliminated? | [§3 · 无限维约化与真实谱](Proof.md#3-无限维约化与真实谱) | [Full pencil](../HPTBW/Reduction/FullPencil.lean) · [Schur reduction](../HPTBW/Reduction/Schur.lean) |
| What determines the coupling? | [§4 · 两个非对角元的共同因子](Proof.md#4-两个非对角元的共同因子) | [Harmonics](../HPTBW/Stokes/Harmonic.lean) |
| Why is growth strictly positive? | [§5 · 全参数正性证书](Proof.md#5-全参数正性证书) | [Sign](../HPTBW/Instability/Quadratic/Sign.lean) · [Growth](../HPTBW/Instability/Quadratic/Growth.lean) |
| How do we recover a periodic perturbation? | [§6 · 回到原问题](Proof.md#6-回到原问题) | [Fourier result](../HPTBW/Instability/Quadratic/Conjecture.lean) · [Periodic eigenproblem](../HPTBW/PhysicalSpace/PhysicalPDE.lean) · [Evolution](../HPTBW/PhysicalSpace/Evolution.lean) |

## Which proof should I read?

- [数学证明 · Main text](Proof.md) is the six-section mathematical argument in Chinese. Its equation numbers are local to this text.
- [独立推导 · Review derivation](../verification/audits/review/Proof.md) ([HTML](https://dzhresearch.github.io/HPTBW-formalization/verification/audits/review/Proof.html) · [PDF](https://dzhresearch.github.io/HPTBW-formalization/verification/audits/review/Proof.pdf)) develops the argument in nine sections. Section 9 includes extensions beyond the Lean statements.
- [早期稿 · Historical draft](research/archive/proof/Proof.md) preserves the earlier problem statement and its then-current verification scope.

For the original paper, see [Creedon et al. (2021)](https://doi.org/10.3390/fluids6040136). For development milestones, see [研究历史](research/README.md).

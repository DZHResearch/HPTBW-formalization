# P5 · A three-term expansion for the collision wavenumber

[Index](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.md) · [简体中文](README.zh-CN.md) · [Source guide](HPTBW/README.md)

[![P5 Lean verification](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p5)](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap5)

## Original passage

> “In fact, the sequence {k(p; α)} must grow at least linearly as |p| → ∞. Formal arguments suggest quadratic growth in this limit.”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**Appendix B, p. 21, second consequence of Lemma A3**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=21)

## Main result

At fixed α > 0 the magnitude of the collision wavenumber grows quadratically with the mode gap, with leading coefficient tanh(α)/4.

Let q be the absolute value of the integer mode gap p. As q → ∞ the collision wavenumber satisfies the following expansion.

**∣k(p, α)∣ = (tanh α / 4) q² + q / 2 + 1 / (4 tanh α) + o(1).**

## Proof outline

| Argument | Lean source |
| --- | --- |
| Signed collision equation | [`P5Collision.lean`](HPTBW/Asymptotics/P5Collision.lean) |
| Remainder estimates | [`P5Expansion.lean`](HPTBW/Asymptotics/P5Expansion.lean) |
| Two-sided limit for integer gaps | [`P5.lean`](HPTBW/P5.lean) |

## Lean 4 formal proof

[`p5`](https://github.com/DZHResearch/HPTBW-formalization/blob/670a6dcb2c9906605c3c2bcd13bd38d490690f0e/HPTBW/P5.lean#L50) · [Mathematical notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/670a6dcb2c9906605c3c2bcd13bd38d490690f0e/docs/P5.md)

```lean
import HPTBW

#check HPTBW.P5.p5
```

## Build and verification

Run these commands from the repository root on branch `p5`.

```sh
lake exe cache get
lake build
```

[Theorem axiom audit](verification/TheoremAudit.lean) · [Kernel replay](verification/P5Replay.lean) · [Comparator configuration](verification/comparator.json) · [Workflow](.github/workflows/lean.yml)

Related  ·  [P4 Higher orders](https://github.com/DZHResearch/HPTBW-formalization/blob/p4/README.md)

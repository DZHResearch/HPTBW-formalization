# P5 · A three-term expansion for the collision wavenumber

[Index](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.md) · [简体中文](README.zh-CN.md) · <a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=21">p. 21, Lemma A3, item 2</a>

**How fast does the collision wavenumber grow with the mode gap?**

At fixed α > 0 the magnitude of the collision wavenumber grows quadratically with the mode gap, with leading coefficient tanh(α)/4.

Let q be the absolute value of the integer mode gap p. As q → ∞ the collision wavenumber satisfies the following expansion.

**∣k(p, α)∣ = (tanh α / 4) q² + q / 2 + 1 / (4 tanh α) + o(1).**

## Lean 4 formal proof

[`p5`](https://github.com/DZHResearch/HPTBW-formalization/blob/670a6dcb2c9906605c3c2bcd13bd38d490690f0e/HPTBW/P5.lean#L50) · [Mathematical notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/670a6dcb2c9906605c3c2bcd13bd38d490690f0e/docs/P5.md)

Related  ·  [P4 Higher orders](https://github.com/DZHResearch/HPTBW-formalization/blob/p4/README.md)

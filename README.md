# P2 · A closed spectral isola near the p = 2 collision

[Index](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.md) · [简体中文](README.zh-CN.md) · <a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10">p. 10, below Fig. 3</a>

**How does the ellipse in Figure 4 describe the local p = 2 isola?**

As the Floquet exponent μ varies, the growing and decaying branches meet at two endpoints. Their closed curve approaches an ellipse after rescaling by ε².

P1 gives one value of μ with growth. Writing μ = μ₀ + ε²t identifies every periodic Bloch eigenvalue in the specified local window, the endpoints of the unstable interval and the maximum growth rate.

## Lean 4 formal proof

[`p2_ellipse`](https://github.com/DZHResearch/HPTBW-formalization/blob/6f987fe91bf463c9b458a787bea03087a34e3752/HPTBW/P2.lean#L63) · [Mathematical notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/6f987fe91bf463c9b458a787bea03087a34e3752/docs/P2.md)

Related  ·  [P1 Quadratic instability](https://github.com/DZHResearch/HPTBW-formalization/blob/main/docs/P1.md) · [A2 Floquet exponent](https://github.com/DZHResearch/HPTBW-formalization/blob/a2/README.md)

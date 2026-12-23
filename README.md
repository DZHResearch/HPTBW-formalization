# P4 · Growth at higher mode gaps and a sixth-order exception

[Index](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.md) · [简体中文](README.zh-CN.md) · <a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=18">p. 18, §6, ¶2</a>

**Must the first nonzero growth term always occur at order p?**

For each fixed integer p ≥ 4, the local isola width and peak growth are of order p outside a finite set of depths. At one exceptional depth for p = 4 both are of order six.

The order-p upper bound holds at every positive depth. The exceptional set depends on p. Outside that set the leading coefficient is nonzero, which fixes the first nonvanishing order.

Sixth-order growth is compatible with the O(εᵖ) upper bound. It rules out a nonzero order-p coefficient at every depth.

## Lean 4 formal proof

[`general_isola`](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L44) · [`sixth_isola`](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L58) · [Mathematical notes (中文)](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/docs/P4.md)

Related  ·  [P3 Quintic instability](https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.md) · [P5 Collision wavenumber](https://github.com/DZHResearch/HPTBW-formalization/blob/p5/README.md)

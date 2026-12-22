# 00 · 原始研究快照

源码 56e1f90，32 个 Lean 模块，见 research/logs/build.log 与 research/logs/axioms.log。复核入口 verification/Audit.lean。此检查点只有条件性组装。请先读 ../HANDOFF.md 与 ../Progress.md。

接续顺序
1. 从 symmetric_germ + steady_germ + unpack_small 合成 Existence。再从 raw_eqs 的差估计得到任意 Branch 与选定解析分支局部相同。
2. 将带权空间的真实算子除以 q，构造 T₀+eN+e²M，J V=I，P=VJ，Q=I−P。用 BaseInverse 证明 D₀=T₀+P 可逆。补空间可用稳定化的全空间表示。
3. 证明两列的系数和归一化，连接实体谱块到 transfer，检查题面全部量词。若只对所构造解析分支建块，则通过局部唯一性转移 Instability。
4. 完整重建并审计最终定理，检查未增加假设及公理。

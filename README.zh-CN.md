# 数学命题与猜想的证明

**[High-Frequency Instabilities of a Boussinesq–Whitham System: A Perturbative Approach](https://doi.org/10.3390/fluids6040136)**<br>
Ryan Creedon, Bernard Deconinck & Olga Trichtchenko · *Fluids* **6** (2021), 136

[English](README.md) · [原文对照](docs/PaperAlignment.zh-CN.md) · [中文标注版 PDF](docs/CDT-2021-annotated.zh-CN.pdf)

本项目用 Lean 4 证明或反驳论文中的数学命题与猜想，并检验三项解析性假设。p 为傅里叶模态编号差。

## 命题与猜想

<table>
  <thead>
    <tr>
      <th>主题</th>
      <th>结论</th>
      <th width="200">Lean 4 证明</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/main/docs/P1.zh-CN.md">P1 · 任意正波数下的二阶失稳</a></td>
      <td>猜想成立。对每个正波数，p = 2 时均有二阶增长。</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/68aa8284361d2cfbbe456004fbcbbb76548a99f8/Physical.lean#L38">查看证明</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Amain"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=main" alt="P1 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/p2/README.zh-CN.md">P2 · 局部谱岛的形状</a></td>
      <td>p = 2 的两条谱支闭合，缩放后趋于椭圆。</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/6f987fe91bf463c9b458a787bea03087a34e3752/HPTBW/P2.lean#L63">查看证明</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap2"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p2" alt="P2 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.zh-CN.md">P3 · 临界水深下的五阶失稳</a></td>
      <td>猜想有反例。三阶耦合消失时，p = 3 仍有五阶增长。</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/0656f903e8fa8d4c4fc4e40b146f3a748cf0ea9e/HPTBW/P3Correspondence.lean#L106">查看反例</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap3"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p3" alt="P3 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/p4/README.zh-CN.md">P4 · 一般阶与六阶例外</a></td>
      <td>固定 p ≥ 4，除有限个水深外，最大增长率均为 p 阶。p = 4 有六阶例外。</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L44">一般阶</a> · <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L58">六阶</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap4"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p4" alt="P4 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/p5/README.zh-CN.md">P5 · 碰撞波数的增长</a></td>
      <td>固定正水深，碰撞波数的绝对值随模态差二次增长。</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/670a6dcb2c9906605c3c2bcd13bd38d490690f0e/HPTBW/P5.lean#L50">查看证明</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap5"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p5" alt="P5 Lean verification"></a>
      </td>
    </tr>
  </tbody>
</table>

## 解析性假设

<table>
  <thead>
    <tr>
      <th>主题</th>
      <th>结论</th>
      <th width="200">Lean 4 证明</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/a1/README.zh-CN.md">A1 · 归一化特征对</a></td>
      <td>p = 2 时，沿谱岛内部路径可解析选取特征对，穿越端点时可能失效。</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/7baf22b59ba0b5ed845b7cee3c7b38695fc309ae/HPTBW/A1.lean#L110">查看证明</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa1"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=a1" alt="A1 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/a2/README.zh-CN.md">A2 · Floquet 指数</a></td>
      <td>解析路径覆盖 p = 2 的局部失稳区间，并追踪两端点和最大增长点。</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/dcee0818945c1d31e7d7fdf57b206b209c180ea9/HPTBW/A2.lean#L26">查看证明</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa2"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=a2" alt="A2 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/a3/README.zh-CN.md">A3 · 三阶碰撞的谱支</a></td>
      <td>每个正水深下，两支特征对沿构造的路径族解析延拓。</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/e73bf63f07249a202faa8e201c8c12ca0887346c/HPTBW/A3.lean#L105">查看证明</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa3"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=a3" alt="A3 Lean verification"></a>
      </td>
    </tr>
  </tbody>
</table>

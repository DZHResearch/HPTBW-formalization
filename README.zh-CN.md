# HPT–BW Stokes 波的高频不稳定性

[![Zenodo DOI: 10.5281/zenodo.25653234](https://zenodo.org/badge/DOI/10.5281/zenodo.25653234.svg)](https://doi.org/10.5281/zenodo.25653234)

[English](README.md) · [原文对照](docs/PaperAlignment.zh-CN.md) · [在线读中文标注版](https://dzhresearch.github.io/HPTBW-formalization/docs/CDT-2021-annotated.zh-CN.pdf) · [下载 PDF](https://github.com/DZHResearch/HPTBW-formalization/raw/refs/heads/main/docs/CDT-2021-annotated.zh-CN.pdf) · [P1 证明导读](docs/README.md) · [机器核验](verification/README.md) · [源码导读](HPTBW/README.md)

本项目用 Lean 4 研究 HPT–BW 小振幅周期 Stokes 波的高频谱不稳定性，给出以下论文中五个数学问题的证明或反例，并考察三项解析性假设。

> **[High-Frequency Instabilities of a Boussinesq–Whitham System: A Perturbative Approach](https://doi.org/10.3390/fluids6040136)**<br>
> Ryan Creedon, Bernard Deconinck & Olga Trichtchenko · *Fluids* **6** (2021), 136

## 主要结果

$p$ 表示傅里叶模态编号差。P1–P4 研究碰撞附近的局部 Bloch 点谱，P5 研究零振幅碰撞方程。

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
      <td>任意正波数下，<i>p</i> = 2 的增长率都有严格为正的二阶系数。</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/68aa8284361d2cfbbe456004fbcbbb76548a99f8/Physical.lean#L38">查看证明</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Amain"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=main" alt="P1 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/p2/README.zh-CN.md">P2 · 局部谱岛的形状</a></td>
      <td><i>p</i> = 2 的两条局部谱支构成闭曲线，缩放后趋于椭圆。</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/6f987fe91bf463c9b458a787bea03087a34e3752/HPTBW/P2.lean#L63">查看证明</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap2"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p2" alt="P2 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.zh-CN.md">P3 · 临界水深下的五阶失稳</a></td>
      <td><strong>反例。</strong>在三阶耦合恰好为零的临界水深，<i>p</i> = 3 仍有五阶增长。</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/0656f903e8fa8d4c4fc4e40b146f3a748cf0ea9e/HPTBW/P3Correspondence.lean#L106">查看反例</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap3"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p3" alt="P3 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/p4/README.zh-CN.md">P4 · 一般阶与六阶例外</a></td>
      <td>固定 <i>p</i> ≥ 4，除有限个水深外，峰值增长率为 <i>p</i> 阶。<i>p</i> = 4 时有一个六阶例外。</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L44">一般阶</a> · <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L58">六阶</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap4"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p4" alt="P4 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/p5/README.zh-CN.md">P5 · 碰撞波数的增长</a></td>
      <td>固定正水深，碰撞波数的绝对值具有以二次项为首项的三项渐近展开。</td>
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
      <td><i>p</i> = 2 时，沿谱岛内部的解析路径可解析选取归一化特征对，穿越端点时可能失效。</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/7baf22b59ba0b5ed845b7cee3c7b38695fc309ae/HPTBW/A1.lean#L110">查看证明</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa1"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=a1" alt="A1 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/a2/README.zh-CN.md">A2 · Floquet 指数</a></td>
      <td>解析路径覆盖 <i>p</i> = 2 的局部失稳区间，并追踪两端点和最大增长点。</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/dcee0818945c1d31e7d7fdf57b206b209c180ea9/HPTBW/A2.lean#L26">查看证明</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa2"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=a2" alt="A2 Lean verification"></a>
      </td>
    </tr>
    <tr>
      <td><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/a3/README.zh-CN.md">A3 · 三阶碰撞的谱支</a></td>
      <td><i>p</i> = 3 时，每个正水深下的两支特征对均可沿构造的路径族解析延拓。</td>
      <td>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/blob/e73bf63f07249a202faa8e201c8c12ca0887346c/HPTBW/A3.lean#L105">查看证明</a><br>
        <a href="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa3"><img src="https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=a3" alt="A3 Lean verification"></a>
      </td>
    </tr>
  </tbody>
</table>

## 构建与核验

`main` 对应 P1。其余结果使用同名小写分支（如 `p4`）。在所选分支的仓库根目录运行以下命令。

```sh
lake exe cache get
lake build
```

[定理级公理审计](verification/TheoremAudit.lean) · 每项核心定理的公理依赖见对应分支的工作流运行摘要。

每行徽章显示对应分支的自动核验状态。点击徽章可查看运行记录。在 `main` 中使用 `import HPTBW`，从[周期波主定理](HPTBW/Physical.lean#L46)开始阅读。

## 引用

引用 P1–P5 和 A1–A3 的完整 Lean 证明时，请使用以下归档版本。

> Dai, Z. (2026). *High-Frequency Instabilities of HPT–BW Stokes Waves: Lean 4 Proofs for P1–P5 and A1–A3* (Version 2026.12.26) [Computer software]. Zenodo. [https://doi.org/10.5281/zenodo.25653234](https://doi.org/10.5281/zenodo.25653234)

引用单项证明时，请根据归档包内的 `manifest.json` 注明证明编号、分支和提交哈希。

[引用元数据](CITATION.cff) · [全部版本 DOI](https://doi.org/10.5281/zenodo.25653233)

# Kourovka 9.71 · Fomin 的双传递群有限维表示问题：反例

[预印本 DOI · 10.5281/zenodo.24836661](https://doi.org/10.5281/zenodo.24836661)

**答案是否定的。** Fomin 在 1984 年问，点稳定子局部可解的无限双传递置换群，是否一定在某个域上有非平凡的有限维不可约表示。这里构造的群可数无限，每个点稳定子都局部可解且是完全群，而它在任意域上的每个有限维表示都平凡。[原题](https://arxiv.org/pdf/1401.0300v51#page=37) · [完整中文证明](docs/proof.zh.md) · [英文论文 PDF](paper/fomin-9-71.pdf) · [English](README.md)

反例作用在有理函数域 $K=\mathbb Q(t_q\mid q\in\mathbb Q)$ 上。允许把每个变元乘以仅含更小下标变元的非零有理函数，这些域自同构生成群 $T$。再加入域的乘法和加法平移，得到双传递群。有限多个生成元只涉及有限多个变元，从而给出局部可解性。有理数下标的稠密性给出换位子关系，每个初始段又能在更大的群中重现相应的乘法作用，使按表示维数归纳的证明得以闭合。

Lean 形式化同时覆盖向量空间和矩阵两种原题表述。用固定版本 Lean 4.33.1 和 Python 3，在新克隆中依次运行 `lake exe cache get` 和 `python tools/verify.py`，可复算模块、定理公理依赖、负对照和独立单文件。[最终定理](proof/Fomin971/Final.lean) · [构建说明](BUILD.md) · [单文件证明](standalone/Fomin9_71.lean)

研究由 SRestia 项目组织。Claude Fable 5.2 提出构造并完成初等证明与模块化 Lean 形式化，Codex 整理英文稿与复现材料。[贡献与审读](verification/provenance.md) · [发布前文献核验](verification/literature-check.md)

首发提交已在 Windows 原生环境和 Linux/WSL 的空构建目录中分别复算，复用固定版本的依赖缓存。Linux 的独立克隆经 Windows Git 从 GitHub 下载，再复制到 ext4 目录编译。两端均通过全部模块、定理公理、负对照及单文件复算。[Windows 记录](verification/public-clone-windows.txt) · [Linux 记录](verification/public-clone-linux.txt)

## 本项目中的难度评级

在我们的项目中，这道题评为 **66/120，第 4-low 层**。

**评分方法。** 分数估计的是"从公开文献出发，独立做完整题"的难度，属主观估计，误差约 ±10。由一个 AI 模型提出分数，另一家厂商的模型质疑并调整。尺子从 1 到 120，分六层，每层 20 分，再按三分位分为 low、medium、high；千禧年难题级在 120。大致每升一层，所需投入增加一个数量级。已解决的名题按其解决之前的难度放置。校准点：Elizalde 猜想 6.2 ≈ 52，Chen–Lin 问题 6.2 ≈ 58。

| 层 | 分数 | 大致投入 | 参照 |
| --- | --- | --- | --- |
| 1 | 1–20 | 课程习题 | — |
| 2 | 21–40 | 竞赛高手几小时到几天 | 奥数难题 |
| 3（low / medium / high） | 41–47 / 48–53 / 54–60 | 强博士生或专家几周到几个月 | 论文末尾的问题；问题栏与 Kourovka 类问题 |
| 4（low / medium / high） | 61–67 / 68–73 / 74–80 | 专家几个月到几年，或大规模计算 | R(4,5) = 25；不存在 10 阶射影平面 |
| 5（low / medium / high） | 81–87 / 88–93 / 94–100 | 开放几十年，顶尖团队突破 | 敏感度猜想；四色定理；素数间隔有界 |
| 6（low / medium / high） | 101–107 / 108–113 / 114–120 | 半个世纪到上百年的中心问题，直至千禧年难题 | Mordell 猜想；费马大定理；庞加莱猜想 |

# Kourovka 9.71 · Fomin 的双传递群有限维表示问题：反例

[预印本 DOI · 10.5281/zenodo.24836661](https://doi.org/10.5281/zenodo.24836661)

**答案是否定的。** Fomin 在 1984 年问，点稳定子局部可解的无限双传递置换群，是否一定在某个域上有非平凡的有限维不可约表示。这里构造的群可数无限，每个点稳定子都局部可解且是完全群，而它在任意域上的每个有限维表示都平凡。[原题](https://arxiv.org/pdf/1401.0300v51#page=37) · [完整中文证明](docs/proof.zh.md) · [英文论文 PDF](paper/fomin-9-71.pdf) · [English](README.md)

反例作用在有理函数域 $K=\mathbb Q(t_q\mid q\in\mathbb Q)$ 上。允许把每个变元乘以仅含更小下标变元的非零有理函数，这些域自同构生成群 $T$。再加入域的乘法和加法平移，得到双传递群。有限多个生成元只涉及有限多个变元，从而给出局部可解性。有理数下标的稠密性给出换位子关系，每个初始段又能在更大的群中重现相应的乘法作用，使按表示维数归纳的证明得以闭合。

Lean 形式化同时覆盖向量空间和矩阵两种原题表述。用固定版本 Lean 4.33.1 和 Python 3，在新克隆中依次运行 `lake exe cache get` 和 `python tools/verify.py`，可复算模块、定理公理依赖、负对照和独立单文件。[最终定理](proof/Fomin971/Final.lean) · [构建说明](BUILD.md) · [单文件证明](standalone/Fomin9_71.lean)

研究由 SRestia 项目组织。Claude Fable 5.2 提出构造并完成初等证明与模块化 Lean 形式化，Codex 整理英文稿与复现材料。[贡献与审读](verification/provenance.md) · [发布前文献核验](verification/literature-check.md)

首发提交已在 Windows 原生环境和 Linux/WSL 的空构建目录中分别复算，复用固定版本的依赖缓存。Linux 的独立克隆经 Windows Git 从 GitHub 下载，再复制到 ext4 目录编译。两端均通过全部模块、定理公理、负对照及单文件复算。[Windows 记录](verification/public-clone-windows.txt) · [Linux 记录](verification/public-clone-linux.txt)

# Kourovka 9.71 — a counterexample to Fomin’s problem on doubly transitive groups

[Preprint DOI · 10.5281/zenodo.24836661](https://doi.org/10.5281/zenodo.24836661)

**Answer to Kourovka Notebook Problem 9.71 (A. N. Fomin): no.** We construct a countably infinite, 2-transitive permutation group with perfect, locally soluble point stabilizers. Every finite-dimensional representation of this group over every field is trivial. This rules out the nontrivial irreducible representation asked for in the ninth issue of the Kourovka Notebook (1984). [Original problem](https://arxiv.org/pdf/1401.0300v51#page=37)

[English paper (PDF)](paper/fomin-9-71.pdf) · [Final Lean theorem](proof/Fomin971/Final.lean#L174) · [LaTeX source](paper/fomin-9-71.tex) · [中文完整证明](docs/proof.zh.md) · [中文首页](README.zh.md)

## The construction

Take the rational function field $K=\mathbb Q(t_q\mid q\in\mathbb Q)$. For each index $j$, multiply $t_j$ by any nonzero rational function in variables strictly below $j$, fixing every other variable. These automorphisms generate a group $T$. The permutations $x\mapsto a\sigma(x)+c$, with $a\in K^\times$, $\sigma\in T$ and $c\in K$, form the group $G$. The ordinary affine maps already act doubly transitively. The stabilizer of zero is $H=K^\times\rtimes T$.

Each finite set of generators of $T$ operates on a finite flag of subfields with abelian successive kernels. Density of the index order makes each generator a commutator. To eliminate representations, apply an induction on the dimension to the group of multipliers, both on the whole index set and inside each proper initial segment. This kills every generator of $H$. Commutators with the multiplier $x\mapsto 2x$ then kill every translation.

## Verify the result

With the pinned Lean toolchain and Python 3, run the following in a fresh clone. On Windows the Python command can be `python`.

```sh
lake exe cache get
python3 tools/verify.py
```

The verifier builds seven substantive modules and their umbrella import, inspects the definitions and axioms, runs a deliberately invalid proof, regenerates the standalone source in memory and compiles it independently. The final theorems are `Fomin971.answer` (vector spaces) and `Fomin971.answer_matrix` (matrices). Each uses only `propext`, `Classical.choice` and `Quot.sound`. [Final statements](proof/Fomin971/Final.lean) · [Single-file proof](standalone/Fomin9_71.lean) · [Build details](BUILD.md)

Published by SRestia as an AI-assisted research working paper. Claude Fable 5.2 developed the construction, elementary proof and modular Lean formalization. Codex prepared the English paper and reproducibility package. [Provenance and review](verification/provenance.md) · [Prepublication literature check](verification/literature-check.md)

The first public commit was rebuilt on native Windows and Linux/WSL in empty project build directories using the pinned dependency caches. The Linux checkout was fetched over HTTPS using Windows Git and then copied to an ext4 directory. Both platforms checked the two final statements, axioms, negative control and single-file proof. [Windows transcript](verification/public-clone-windows.txt) · [Linux transcript](verification/public-clone-linux.txt)

## Difficulty in our project

In our project this problem is rated **66/120, layer 4-low**.

**How we score.** The score rates the difficulty of the problem itself, as it stood before it was solved; it is not lowered by later tools (including our own methods) or by how quickly we solved it. It is subjective, with an error of about ±10. One AI model proposes the score and a model from another vendor challenges and adjusts it. The scale runs from 1 to 120 in six layers of 20 points, each split into low, medium and high thirds, with Millennium Prize problems at 120. Effort grows roughly by an order of magnitude per layer. Solved famous problems are placed by their difficulty before they were solved. Calibration points: Elizalde's Conjecture 6.2 ≈ 52 and Chen–Lin's Problem 6.2 ≈ 58.

| Layer | Score | Typical effort | Reference examples |
| --- | --- | --- | --- |
| 1 | 1–20 | Textbook exercises | — |
| 2 | 21–40 | Hours to days for a strong competitor | Hard olympiad problems |
| 3 (low / medium / high) | 41–47 / 48–53 / 54–60 | Weeks to months for a strong PhD student or an expert | Problems posed at the end of papers; problem-column and Kourovka-type problems |
| 4 (low / medium / high) | 61–67 / 68–73 / 74–80 | Months to years for experts, or large computations | R(4,5) = 25; nonexistence of a projective plane of order 10 |
| 5 (low / medium / high) | 81–87 / 88–93 / 94–100 | Open for decades; breakthroughs by top teams | Sensitivity conjecture; four colour theorem; bounded prime gaps |
| 6 (low / medium / high) | 101–107 / 108–113 / 114–120 | Central problems open for 50–100+ years up to Millennium level | Mordell conjecture; Fermat's Last Theorem; Poincaré conjecture |

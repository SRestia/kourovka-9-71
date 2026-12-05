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

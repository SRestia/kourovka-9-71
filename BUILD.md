# Building and checking

Lean 4.33.1 (`lean-toolchain`), mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` (`lake-manifest.json`). Warnings are errors (`lakefile.toml`).

```sh
lake exe cache get
lake build
lake env lean tools/Audit.lean            # axioms and final statements
lake env lean tools/NegativeControl.lean  # must FAIL with a type mismatch
```

## Modules (`proof/Fomin971/`)

| File | Content |
|---|---|
| `Defs.lean` | `LocallySolvable` |
| `Abstract.lean` | `no_rep_of_tower`: a tower of abelian subgroups with perfect, locally soluble initial segments has no non-trivial finite-dimensional representation |
| `Model.lean` | `K = FractionRing (MvPolynomial ℚ ℚ)`, variables `t`, subfields `below j`, existence of the scaling automorphisms (`exists_scale`) |
| `LocSolv.lean` | general lemmas on local solubility |
| `Triangular.lean` | `sig j b`, relations (R3), (R4), solubility of the finite triangular groups, `Tbig` locally soluble |
| `Tower.lean` | the tower `A : WithTop ℚ → Subgroup (Perm K)`, its five hypotheses, `H`, `H_no_rep` |
| `Final.lean` | `G`, 2-transitivity, stabilizers, `G_no_rep`, `OriginalQuestion`, `answer`, and the matrix variant |

## What is checked

`Fomin971.answer : ¬ Fomin971.OriginalQuestion.{u, v}`, where `OriginalQuestion` quantifies over all permutation groups `Γ ≤ Equiv.Perm X` (`X : Type`) that are infinite, 2-transitive, with every point stabilizer locally soluble, and asks for a field `F`, a finite-dimensional `F`-space `V` and `ρ : Γ →* (V →ₗ[F] V)` that is irreducible (`V` non-zero, only trivial invariant submodules) and non-trivial (`∃ g, ρ g ≠ 1`). `answer_matrix` is the same with `ρ : Γ →* GL (Fin n) F`.

Recorded run (clean directory, Linux/WSL): [verification/linux-audit-2026-12-04.txt](verification/linux-audit-2026-12-04.txt). All listed theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

## Fresh clone

Install the toolchain named in `lean-toolchain` using elan. In a fresh clone, run `lake exe cache get` to fetch the pinned dependencies and their compiled libraries, then `python3 tools/verify.py` (or `python tools/verify.py` on Windows). Python 3.8+ and Git are required. The verifier checks the mathlib checkout and the SHA-256 hashes of the proof, build inputs, manuscript and verifier before running Lake. Run in a new clone to ensure there are no project build products.

The final step checks that the standalone source is byte-for-byte reproducible, then compiles it directly against Mathlib with warnings treated as errors. To regenerate it after modifying the modules, run `python3 standalone/build.py`. The seven module bodies appear in dependency order inside separate Lean sections. To rebuild the paper, run `pdflatex paper/fomin-9-71.tex` twice from the project root.

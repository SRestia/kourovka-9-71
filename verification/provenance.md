# Provenance and review

A. N. Fomin posed Problem 9.71 in the ninth issue of the Kourovka Notebook (1984). SRestia coordinated this investigation and publishes the working paper and proof files.

A Claude Fable 5.2 scouting session proposed the triangular automorphism group of the rational function field. Its initial argument used Zassenhaus' bound on the derived length of soluble linear groups. The main Claude session supplied the elementary dimension induction in the manuscript and the tower formulation used in Lean. Three Claude sessions implemented the modular proof against the interfaces specified by the main session.

A separate Claude session reviewed the written proof. The researchers revised the exposition before two GPT reviews, one of the proof and one of the final dossier including the formal definitions and final Lean source. The final GPT reviewer read the supplied text. The earlier Linux build was run by the project and its output is preserved here. [Original Linux audit](linux-audit-2026-12-04.txt)

Codex prepared the English manuscript, bilingual repository, deterministic single-file presentation and cross-platform verifier. The mathematical statements, including the vector-space and matrix formulations, are in the original modular sources. [Final Lean file](../proof/Fomin971/Final.lean)

Gemini reviewed the English manuscript in two rounds. The revisions identify the principal initial segments explicitly, state the dimension induction as a proposition, and credit Berrick’s Example 1.2 and the classical Zassenhaus bound. These were project-arranged AI reviews. The preprint is signed by Shuo Zhang (SRestia).

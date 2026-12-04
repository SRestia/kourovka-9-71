"""Assemble the seven Lean modules using only their external import."""
import argparse
from pathlib import Path

root = Path(__file__).resolve().parents[1]
modules = ("Defs", "Abstract", "Model", "LocSolv", "Triangular", "Tower", "Final")
parts = ["import Mathlib\n"]
for module in modules:
    source = (root / "proof" / "Fomin971" / f"{module}.lean").read_text(encoding="utf-8")
    body = "\n".join(line for line in source.splitlines() if not line.startswith("import ")).strip()
    parts.append(f"\n-- Fomin971.{module}\nsection\n{body}\nend\n")
parts.append("\n#print axioms Fomin971.answer\n#print axioms Fomin971.answer_matrix\n")
assembled = "".join(parts).encode("utf-8")
target = root / "standalone" / "Fomin9_71.lean"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true")
if parser.parse_args().check:
    if target.read_bytes() != assembled:
        raise SystemExit("Standalone proof differs from the modular sources.")
    print("Standalone proof matches the modular sources byte for byte.")
else:
    target.write_bytes(assembled)

#!/usr/bin/env python3
"""Run under lake env. Replay every project module, then check the axiom report."""
import json
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
modules = sorted(p.relative_to(root).with_suffix("").as_posix().replace("/", ".")
                 for p in root.rglob("*.lean") if p.relative_to(root).parts[0] not in {".lake", ".git"})
for name in modules:
    subprocess.run(["leanchecker", name], cwd=root, check=True)
    print("PASS leanchecker", name, flush=True)
print(f"PASS {len(modules)}/{len(modules)} project modules")
config = json.loads((root / "comparator.json").read_text())
allowed = {"propext", "Quot.sound", "Classical.choice"}
if set(config["permitted_axioms"]) != allowed:
    raise SystemExit("unexpected permitted axioms")
p = subprocess.run(["lean", "Audit.lean"], cwd=root, text=True,
                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(p.stdout, end="")
p.check_returncode()
seen = []
for name, used in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", p.stdout):
    if set(used.split(", ")) != allowed:
        raise SystemExit("unexpected dependencies on " + name)
    seen.append(name)
if seen != config["theorem_names"]:
    raise SystemExit("incomplete axiom report")
print(f"PASS exact standard dependencies for {len(seen)}/{len(seen)} results")

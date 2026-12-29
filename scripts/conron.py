#!/usr/bin/env python3
"""Additional local comparison with the bundled con-ron verifier."""
from argparse import ArgumentParser
import json
from pathlib import Path
import subprocess
import tempfile

p = ArgumentParser(description=__doc__)
p.add_argument("--inadvisably-no-sandbox", action="store_true")
args = p.parse_args()
root = Path(__file__).resolve().parents[1]
config = json.loads((root / "comparator.json").read_text())
config["external_kernels"] = {"con-ron": ["con-ron", "--verified"]}
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "extra.json"
    path.write_text(json.dumps(config))
    cmd = ["lake", "comparator", "--config", str(path)]
    if args.inadvisably_no_sandbox:
        cmd.append("--inadvisably-no-sandbox")
    print("Temporary comparison settings", json.dumps(config), flush=True)
    raise SystemExit(subprocess.run(cmd, cwd=root).returncode)

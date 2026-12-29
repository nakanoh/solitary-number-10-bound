#!/usr/bin/env python3
"""Run under lake env. Check the baseline and require a proof-specific rejection per edit."""
from pathlib import Path
import subprocess
import tempfile
import re

root = Path(__file__).resolve().parents[1]
solution = (root / "Solution.lean").read_text()
tests = [
    ("sigma_ten_bound: raise exponent", "10 ^ 80 < n", "10 ^ 81 < n"),
    ("sigma_ten_bound: break the ratio", "5 * σ 1 n = 9 * n", "5 * σ 1 n = 8 * n"),
    ("sigma_ten_bound: allow ten", "hne : n ≠ 10", "hne : n ≠ 11"),
    ("friendly_ten_gt: reverse inequality", "10 ^ 80 < n := by\n  obtain ⟨hn", "n < 10 ^ 80 := by\n  obtain ⟨hn"),
    ("friendly_ten_gt: change the friend", "hf : Friendly n 10", "hf : Friendly n 9"),
    ("is_ten_solitary_up_to: increase cutoff", "m ≤ 10 ^ 80", "m ≤ 10 ^ 81"),
    ("is_ten_solitary_up_to: reverse conclusion", "Friendly m 10 → m = 10", "Friendly m 10 → m ≠ 10"),
]
cases = [(label, solution.replace(old, new, 1)) for label, old, new in tests if old in solution]
if len(cases) != len(tests):
    raise SystemExit("one of the expected edits was not applicable")
# Two independent arithmetic checks. Both are valid before mutation.
base = """module
import Solitary.Trace5
open Solitary
example : Cases 1 1 5 1 116 := stop 1 1 5 1 116 (Eq.refl true)
example : Nat.Prime 3 := Pratt.prime 3 2 0 (.cons prime_2 .nil) (Eq.refl true)
"""
cases += [("omit last feasible exponent at root", base.replace("116", "114")),
          ("corrupt primality witness for 3", base.replace("prime 3 2 0", "prime 3 1 0"))]
with tempfile.TemporaryDirectory(dir=root) as tmp:
    path = Path(tmp) / "Probe.lean"
    def run(text):
        path.write_text(text)
        proc = subprocess.run(["lean", str(path.relative_to(root))], cwd=root, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
        return proc.returncode, proc.stdout.replace(str(path.relative_to(root)), "Probe.lean")
    for control in (solution, base):
        code, out = run(control)
        if code:
            raise SystemExit("control failed: " + out)
    print("PASS both unmodified controls")
    for label, source in cases:
        code, out = run(source)
        msg = re.search(r"Probe\.lean:\d+:\d+: error(?:\([^)]*\))?: [^\n]*", out)
        if code != 1 or not msg or not re.search(
                "mismatch|failed|unsolved goals|contradiction|expected to have type", out, re.I):
            raise SystemExit(f"{label}: missing expected rejection ({code})\n{out}")
        print(f"REJECT {label} (exit {code})\n{out.rstrip()}\n", flush=True)
print(f"PASS {len(cases)}/{len(cases)} Lean mutations rejected")

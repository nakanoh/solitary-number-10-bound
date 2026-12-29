#!/usr/bin/env python3
"""Check files and theorem metadata. Requires Python 3.11+, PyYAML and jsonschema."""
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import tomllib
import jsonschema
import yaml

root = Path(__file__).resolve().parents[1]
os.chdir(root)


def check(ok, msg):
    if not ok:
        raise SystemExit(msg)


def files():
    for directory, subdirs, names in os.walk("."):
        if directory == ".":
            subdirs[:] = [d for d in subdirs if d not in (".lake", ".git")]
        for name in subdirs + names:
            p = Path(directory) / name
            check(not p.is_symlink(), f"symlink: {p}")
        for name in names:
            p = Path(directory) / name
            check(p.is_file(), f"irregular file: {p}")
            yield p


class NoDuplicateKeys(yaml.SafeLoader):
    def construct_mapping(self, node, deep=False):
        keys = [self.construct_object(k) for k, _ in node.value]
        check(len(set(keys)) == len(keys), "duplicate key in YAML")
        return super().construct_mapping(node, deep)


all_files = set(files())
check(all(Path(n) in all_files for n in [
    "formalization.yaml", "LICENSE", "README.md", "Challenge.lean", "Solution.lean",
    "lakefile.toml", "lake-manifest.json", "lean-toolchain", "comparator.json",
    ".github/workflows/verify.yml"]), "missing required regular file")
check(Path("LICENSE").read_text().strip().startswith("Apache License"), "license")
check(Path("formalization.yaml").stat().st_size <= 256 * 1024, "metadata size")
schema_bytes = Path("audit/v0.4.schema.json").read_bytes()
check(sha256(schema_bytes).hexdigest() ==
      "25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce", "schema changed")
meta = yaml.load(Path("formalization.yaml").read_bytes(), Loader=NoDuplicateKeys)
jsonschema.Draft7Validator(json.loads(schema_bytes)).validate(meta)
check(meta["version"] == "v0.4" and meta["project"]["license"] == "Apache-2.0", "metadata")
for field in ("authors", "responsible_maintainers", "description"):
    check(meta["project"][field], "missing field " + field)
check(meta["classification"]["arxiv"] and meta["classification"]["msc2020"], "classification")
check(all(src["title"] and src["relationship"] for src in meta["sources"]), "sources")
check(any(src["relationship"] == "formalizes" for src in meta["sources"]), "source origin")
check(meta["project"]["authors"] == ["Hirofumi Nakano"], "incorrect project.authors")
check(meta["project"]["responsible_maintainers"] == ["Hirofumi Nakano"],
      "incorrect project.responsible_maintainers")
check("なかの" not in Path("README.md").read_text(), "unexpected README attribution")
check("Copyright 2026 Hirofumi Nakano" in Path("LICENSE").read_text(), "copyright missing")
check("[yyyy]" not in Path("LICENSE").read_text(), "license year placeholder")
print("PASS authors and responsible_maintainers both equal ['Hirofumi Nakano']")
print("PASS README name exclusions, copyright line and license year")
print("PASS formalization.yaml v0.4 Draft 7 and project metadata checks")
cfg = json.loads(Path("comparator.json").read_bytes())
names = ["SolitaryNumber." + n for n in
         ("sigma_ten_bound", "friendly_ten_gt", "is_ten_solitary_up_to")]
check(cfg == dict(challenge_module="Challenge", solution_module="Solution",
                  theorem_names=names, permitted_axioms=["propext", "Quot.sound", "Classical.choice"]),
      "unexpected Comparator config")
check(names == [item["declaration"] for item in meta["status"]["main_results"]], "results")
lake = tomllib.loads(Path("lakefile.toml").read_text())
check("allowNonModules" not in str(lake), "module override")
pin = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
check(lake["require"] == [dict(name="mathlib", scope="leanprover-community", rev=pin)], "pin")
check(Path("lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0", "toolchain")
manifest = json.loads(Path("lake-manifest.json").read_text())
check(manifest["packages"][0]["rev"] == pin, "wrong Mathlib in lock")
print("PASS toolchain, Mathlib, 4 config keys, 3 selected names, 3 permitted axioms")
ban = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b")
lean = sorted(p for p in all_files if p.suffix == ".lean")
for path in lean:
    code = path.read_text()
    lines = code.splitlines()
    size = path.stat().st_size
    check(lines[0] == "module" and len(lines) <= 10000, "invalid header or length " + str(path))
    if path.name == "Challenge.lean":
        check(len(lines) <= 1000 and size <= 102400, "Challenge too large")
        check(ban.findall(code) == ["sorry"]*3 and lines.count("  sorry") == 3, "Challenge holes")
    else:
        check(not ban.search(code), "forbidden proof token " + str(path))
    print(f"PASS {path}: {len(lines)} lines, {size} bytes")
print(f"PASS {len(lean)} module headers, 0 symlinks, 0 forbidden proof tokens, 3 statement holes")
wf = yaml.load(Path(".github/workflows/verify.yml").read_bytes(), Loader=NoDuplicateKeys)
check(wf["jobs"]["verify"]["steps"][-1]["run"].strip() == "lake comparator", "sandbox CI step")
print("PASS workflow YAML and sandbox command")
if Path("SHA256SUMS").exists():
    sums = {}
    for line in Path("SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        path = Path(name)
        check(path in all_files and path not in sums, "bad or duplicate manifest entry")
        check(digest == sha256(path.read_bytes()).hexdigest(), "file mismatch " + name)
        sums[path] = digest
    check(set(sums) == all_files - {Path("SHA256SUMS")}, "manifest coverage")
    print("PASS SHA256SUMS exact coverage and integrity", len(sums))

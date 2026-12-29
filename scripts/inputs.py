#!/usr/bin/env python3
"""Optional provenance check against the private input archive and the public source."""
from argparse import ArgumentParser
from hashlib import sha1, sha256
import json
from pathlib import Path
import zipfile

root = Path(__file__).resolve().parents[1]
archive_digest = "ba7397012b73e3365d248c63d22851eba588610e046babe8f1109b886d3eb651"
commit = "d3dbc6f0a6e87ee69238d653b045db30ca5a6c63"
blob = "4839a096a710b68500a522887c3fa0c4dca1f3ee"
source_hash = "b7fd25c1474363582c7278e94eda1818a0735f4c557458c596e624d5aae87da0"
defs_hash = "a322d9ac7943769411dc68ec41f1fd51ec240be71e1c74a5ac373fbd196ef298"
entry = json.loads((root / "audit/checked-entry.json").read_bytes())
parser = ArgumentParser(description=__doc__)
parser.add_argument("--archive", type=Path)
parser.add_argument("--upstream", type=Path)
args = parser.parse_args()


def require(b, why):
    if not b:
        raise SystemExit(why)


if args.archive:
    data = args.archive.read_bytes()
    require(len(data) == 274724 and sha256(data).hexdigest() == archive_digest, "wrong input")
    print("PASS input bytes", len(data), "sha256", archive_digest)
    with zipfile.ZipFile(args.archive) as z:
        sums = {line.split()[1].removeprefix("./"): line.split()[0]
                for line in z.read("SHA256SUMS").decode().splitlines()}
        checked = json.loads(z.read("checked_list.json"))
        require(checked["commit"] == commit, "commit mismatch")
        require(checked["repository"] == "google-deepmind/formal-conjectures", "wrong repository")
        require([i for i in checked["checked"] if i["stem"] == "SolitaryNumber"] == [entry],
                "checked entry mismatch")
        members = [n for n in z.namelist() if n.startswith("audit/friend10/")]
        require(len(members) == 5, "wrong item count")
        for name in members:
            src = z.read(name)
            require(sha256(src).hexdigest() == sums[name] and src == (root / name).read_bytes(),
                    "attachment mismatch: " + name)
            print("PASS input manifest and packaged bytes", sums[name], name)
        print("PASS checked_list.json selection, exact commit and all five audit files")
require(entry["source_sha256"] == source_hash, "unexpected recorded hash")
require(entry["path"] == "FormalConjectures/Wikipedia/SolitaryNumber.lean", "wrong path")
require(entry["targets"][0]["line"] == 52 and entry["targets"][0]["declaration"] ==
        "is_ten_solitary", "wrong target")
if args.upstream:
    src = args.upstream.read_bytes()
    oid = sha1(b"blob %d\0" % len(src) + src).hexdigest()
    require(sha256(src).hexdigest() == source_hash and oid == blob, "public file mismatch")
    require(src.splitlines()[51] == b"theorem is_ten_solitary : IsSolitary 10 := by", "wrong type")
    defs = src[src.index(b"open ArithmeticFunction.sigma"):src.index(b"/--\n**Is 10")]
    require(sha256(defs).hexdigest() == defs_hash, "upstream definitions changed")
    print("PASS upstream", commit, entry["path"], len(src), "bytes")
    print("PASS SHA256", source_hash, "Git blob", oid)
    print("PASS exact upstream question at line 52:", src.splitlines()[51].decode())
for file in ("Challenge.lean", "Solution.lean"):
    code = (root / file).read_bytes()
    defs = code[code.index(b"open ArithmeticFunction.sigma"):code.index(b"/-- The strict bound")]
    require(sha256(defs).hexdigest() == defs_hash, file + " definition block mismatch")
    print("PASS", file, "exact Friendly and IsSolitary source block", defs_hash)

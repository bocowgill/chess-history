#!/usr/bin/env python3
"""Check the textual statement and source boundaries of the standalone package."""
import argparse
import hashlib
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
modules = root / "ChessPerfectPlay" / "Chess5154"
challenge = (root / "Challenge.lean").read_text()
frozen = (modules / "Frozen.lean").read_text()


def decl(s, name):
    match = re.search(r"^def " + re.escape(name) + r"\b[\s\S]*?(?=\n\s*\n)", s, re.M)
    assert match, name
    return match.group()


# The shared original declarations are literally identical.
a = challenge.split("namespace Chess\n", 1)[1].split("/-- A game at which no automatic")[0]
b = frozen.split("namespace Chess\n", 1)[1].split("/-- White has a strategy that guarantees")[0]
assert a.strip() == b.strip()
defs = {
    "Play": ["Live", "seat"],
    "Reset": ["WinsFrom"],
    "Sanctuary": ["AvoidsFrom"],
    "WinningPolicy": ["WinningPolicy", "SameView", "UsesWindow"],
    "MemoryLower": ["Enriched"],
    "SaveDraw": ["OptimalPolicy"],
    "SharedChoice": ["UsesClaimWindow"],
    "ValueMemory": ["ValueWindow", "ClaimValueWindow"],
}
for file, names in defs.items():
    for name in names:
        assert decl(challenge, name) == decl((modules / (file + ".lean")).read_text(), name), name

config = json.loads((root / "comparator.json").read_text())
expected_names = [n.rsplit(".", 1)[1] for n in config["theorem_names"]]
assert len(expected_names) == 7 and len(set(expected_names)) == 7
assert config["challenge_module"] == "Challenge" and config["solution_module"] == "Solution"
assert set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
files = list(modules.glob("*.lean")) + [root / "Solution.lean"]
for name in expected_names:
    pattern = r"^theorem " + name + r"\b([\s\S]*?) := by"
    ct = re.search(pattern, challenge, re.M)
    matching = [re.search(pattern, f.read_text(), re.M) for f in files]
    matching = [m for m in matching if m]
    assert ct and len(matching) == 1, name
    assert " ".join(ct.group(1).split()) == " ".join(matching[0].group(1).split()), name
assert set(re.findall(r"^theorem (\w+) \(k : ℕ\).*? := by sorry", challenge, re.M | re.S)) == set(expected_names)
assert re.findall(r"^(?:public )?import (.+)$", challenge, re.M) == ["Mathlib"]
assert len(challenge.encode()) <= 100 * 1024 and len(challenge.splitlines()) <= 1000

for f in root.rglob("*.lean"):
    # Skip downloaded dependencies and local artifacts.
    if ".lake" in f.parts:
        continue
    assert not f.is_symlink(), f
    s = f.read_text()
    assert re.search(r"^module\s*$", s, re.M), f
    assert len(s.splitlines()) <= 10000, f
    if f == root / "Challenge.lean":
        assert s.count(":= by sorry") == 7
        continue
    # This scan is complementary to the actual Lean axiom audit.
    code = re.sub(r"/-[\s\S]*?-/", "", s)
    code = re.sub(r"--[^\n]*", "", code)
    assert not re.search(r"\b(sorry|admit|sorryAx|native_decide|ofReduceBool)\b|(?m:^\s*axiom\s)", code), f

parser = argparse.ArgumentParser()
parser.add_argument("--original", type=Path, help="root of the original chess-perfect-play worktree")
args = parser.parse_args()
manifest = json.loads((root / "source-provenance.json").read_text())
assert len(manifest["files"]) == len(list(modules.glob("*.lean"))) == 56
for record in manifest["files"]:
    ported = root / record["path"]
    assert hashlib.sha256(ported.read_bytes()).hexdigest() == record["ported_sha256"], ported
print("PASS: all 56 ported sources match recorded final hashes")
if args.original is not None:
    for record in manifest["files"]:
        original = args.original / record["path"]
        assert hashlib.sha256(original.read_bytes()).hexdigest() == record["sha256"], original
    print("PASS: all 56 input sources match the original provenance hashes")
print(f"PASS: shared frozen declarations and {sum(map(len, defs.values()))} observation/game definitions match exactly")
print("PASS: all seven theorem signatures match literally up to whitespace")
print(f"PASS: Challenge {len(challenge.splitlines())} lines, {len(challenge.encode())} bytes; only Mathlib imported")
print("PASS: module headers, file-size limits, and source trust scan")

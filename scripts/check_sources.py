"""Check the inventory, import boundary, version pins and independent statement."""
import hashlib
import json
from pathlib import Path
import re
import os
import tomllib

root = Path(__file__).resolve().parents[1]
def read(name):
    return (root / name).read_text(encoding="utf-8")

def require(test, detail):
    if not test:
        raise SystemExit(detail)

inventory = json.loads(read("sources.json"))
modules = {r["module"]: r for r in inventory["files"]}
files = set()
for folder, dirs, names in os.walk(root):
    dirs[:] = [d for d in dirs if d not in (".git", ".lake")]
    files.update((Path(folder) / n).relative_to(root).as_posix() for n in names if n.endswith(".lean"))
require(files == {f["path"] for f in modules.values()}, "Module list mismatch")
for name, record in modules.items():
    path = root / record["path"]
    require(not path.is_symlink() and path.is_file(), f"Not a regular source file {path}")
    require(hashlib.sha256(path.read_bytes()).hexdigest() == record["sha256"], f"Changed file {path}")
    require(len(read(path).splitlines()) <= 10000, f"Long file {path}")
    if name != "Challenge":
        require(not re.search(r"\b(sorry|admit|sorryAx|native_decide)\b|^\s*axiom\s", read(path), re.M),
                f"Inspect the proof source {path}")
c = json.loads(read("comparator.json"))
require(c == dict(challenge_module="Challenge", solution_module="Solution",
                 theorem_names=["Palomar470.main_result"], definition_names=[],
                 permitted_axioms=["propext", "Quot.sound", "Classical.choice"]), "Comparator config changed")
require(all(x.startswith("Mathlib.") for x in modules["Challenge"]["imports"]), "Challenge imports")
def visit(name, seen):
    if name in seen or name not in modules:
        return
    seen.add(name)
    for dependency in modules[name]["imports"]:
        visit(dependency, seen)
seen = set()
visit("Solution", seen)
require(seen == set(modules) - {"Challenge", "Checks.Statement", "Checks.Verify"}, "Solution imports")
def claim(filename):
    return read(filename).split("theorem Palomar470.main_result :", 1)[1].split(" :=\n  ", 1)[0].strip()
base = read("Checks/Statement.lean").split("def Claim : Prop :=", 1)[1].split("#print", 1)[0].strip()
require(claim("Challenge.lean") == claim("Solution.lean") == base, "Statement mismatch")
require(read("lean-toolchain").strip() == inventory["lean"], "Toolchain mismatch")
deps = json.loads(read("lake-manifest.json"))["packages"]
expected = tomllib.loads(read("lakefile.toml"))["require"][0]["rev"]
require([p["rev"] for p in deps if p["name"] == "mathlib"] == [expected] == [inventory["mathlib"]], "Mathlib mismatch")
print(f"{len(modules)} local modules, {len(seen)} in Solution including the entry point.")
print("The three statements match. Source hashes and pins match the inventory.")

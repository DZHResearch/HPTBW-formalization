"""Check the arc build transcript, declaration list and kernel replay.

Run from the repository root after running run_arcs.py.
No third-party Python packages are needed. All input logs must be UTF-8.
"""
from pathlib import Path
import hashlib
import json
import re
import sys

def require(test, message):
    if not test:
        raise ValueError(message)

def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

base = Path("verification")
logs = Path(sys.argv[1]) if len(sys.argv) > 1 else base / "evidence" / "degeneracy"
def read(f):
    return f.read_text(encoding="utf-8-sig")

auditfile = base / "ArcAudit.lean"
replayfile = base / "ArcReplay.lean"
audit = read(logs / "arc-audit.txt")
replay = read(logs / "arc-replay.txt")
build = read(logs / "arc-build.txt")
names = re.findall(r"^#print axioms (\S+)$", read(auditfile), re.M)
require(names and len(names) == len(set(names)), "empty or duplicate audit entries")
require(re.findall(r"^#check @(\S+)$", read(auditfile), re.M) == names, "check targets")
require(re.findall(r"^Checked (\S+)$", replay, re.M) == names, "replay targets")
entries = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", audit, re.M)
require([k for k, _ in entries] == names, "missing axiom entry")
standard = {"propext", "Classical.choice", "Quot.sound"}
for k, v in entries:
    require(set(v.split(", ")) == standard, (k, v))
require(not re.search(r"error[:(]|warning:|sorryAx", audit), "Lean audit diagnostic")
require("Unsafe or partial constants skipped by Lean.Replay: 0" in replay.splitlines(), "skips")
require(replay.rstrip().endswith("Project kernel replay successful"), "incomplete replay")
counts = re.search(r"Project modules: (\d+), constants: (\d+), external direct imports: (\d+)", replay)
require(counts, "missing replay counts")
modules, constants, external = map(int, counts.groups())
closure = set(replay.splitlines()[1].removeprefix("#[").removesuffix("]").split(", "))
require(len(closure) == modules, "unexpected module count")
expected = {m.replace(".", "/") + ".lean" for m in closure}
rows = re.findall(r"^(built|base) ([0-9a-f]{64}) (\S+\.lean)$", build, re.M)
require(len(rows) == len(build.splitlines()) == modules, "incomplete build")
require({s for _, _, s in rows} == expected, "build and replay differ")
base_sources = {file:h for h,file in re.findall(r"^([0-9a-f]{64}) (\S+\.lean)$",
    read(base/"evidence/unified-build.txt"), re.M)}
rebuilt = sum(action == "built" for action, _, _ in rows)
danger = re.compile(r"\b(sorry|admit|sorryAx|native_decide|unsafe|implemented_by|skipKernelTC)\b|^\s*(?:private\s+)?axiom\b", re.M)
for action, value, path in rows:
    if action == "base":
        require(not path.startswith("HPTBW/Arc") and base_sources.get(path) == value, "base source "+path)
    f = Path(path)
    require(digest(f) == value, "changed after build " + path)
    require(not danger.search(read(f)), "check source " + path)
files = [auditfile, replayfile, base / "arc_verify.py", base / "run_arcs.py",
         Path("lean-toolchain"), Path("lake-manifest.json"), Path("lakefile.toml")]
files += [logs / ("arc-" + name + ".txt") for name in ("audit", "replay", "build")]
print(json.dumps(dict(
    status="passed", project_modules=modules, rebuilt=rebuilt, cached=modules-rebuilt, project_constants=constants,
    external_direct_imports=external, skipped=0, declarations=len(names),
    axioms=sorted(standard), toolchain=read(Path("lean-toolchain")).strip(),
    sha256={p.as_posix():digest(p) for p in files}
), indent=2))

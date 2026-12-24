"""Run from the repository root with lake env python verification/run_p5.py."""
import hashlib
import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from pathlib import Path
from tempfile import TemporaryDirectory

out = Path(".lake/p5-results")
out.mkdir(exist_ok=True, parents=True)
lean = ["lean", "-j2", "-s65536"]
audit = Path("verification/P5Audit.lean")
replay = Path("verification/P5Replay.lean")
files = {p.stem: p for p in Path("HPTBW").rglob("*.lean")}
deps = {}


def visit(name):
    if name in deps:
        return
    src = files[name].read_text(encoding="utf8")
    deps[name] = re.findall(r"^import HPTBW\.(?:\w+\.)*(\w+)\s*$", src, re.M)
    for dep in deps[name]:
        visit(dep)


def run(args):
    p = subprocess.run(lean + args, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf8")
    if p.returncode:
        print(p.stdout)
        p.check_returncode()
    return p.stdout


def digest(src):
    return hashlib.sha256(src.read_bytes()).hexdigest()


def build(name):
    src = files[name]
    (lib/src).parent.mkdir(parents=True, exist_ok=True)
    before = digest(src)
    msg = run(["-o", str((lib/src).with_suffix(".olean")), str(src)])
    if digest(src) != before:
        raise RuntimeError(f"source changed during compilation: {src}")
    return name, f"{before}  {src.as_posix()}\n{msg}"


visit("P5")
with TemporaryDirectory(dir=out) as tmp:
    lib = Path(tmp).resolve()
    (lib/"HPTBW").mkdir()
    paths = [s for s in os.environ["LEAN_PATH"].split(os.pathsep)
             if s and not (Path(s)/"HPTBW").exists()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(lib), *paths]))
    graph = TopologicalSorter(deps)
    graph.prepare()
    logs = {}
    with ThreadPoolExecutor(4) as pool:
        pending = set()
        while graph.is_active():
            pending.update(pool.submit(build, n) for n in graph.get_ready())
            ready, pending = wait(pending, return_when=FIRST_COMPLETED)
            for future in ready:
                name, logs[name] = future.result()
                graph.done(name)
                print("Compiled", name, flush=True)
    build_log = run(["--version"]) + "Project sources (SHA-256), fresh object directory\n"
    build_log += "".join(logs[n] for n in sorted(logs))
    build_log += f"Successfully rebuilt {len(logs)} project modules.\n"
    a = run([str(audit)])
    r = run(["--run", str(replay)])

names = re.findall(r"^#print axioms (\S+)$", audit.read_text(encoding="utf8"), re.M)
rows = re.findall(r"^'(.+)' depends on axioms:\s*\[([^\]]*)\]", a, re.M)
if "HPTBW.P5.p5" not in names or sorted(names) != sorted(n for n, _ in rows):
    raise RuntimeError("Incomplete axiom report")
for n, axioms in rows:
    if set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise RuntimeError(f"Unexpected axiom in {n}: {axioms}")
listed = re.search(r"^#\[(.+)\]$", r, re.M)
if not listed or set(listed[1].split(", ")) != {"HPTBW." + n for n in deps}:
    raise RuntimeError("Replayed modules differ from the fresh build")
if "Checked HPTBW.P5.p5\n" not in r or "Project kernel replay successful" not in r:
    raise RuntimeError("Replay did not check P5")
for label, text in [("build", build_log), ("audit", a), ("replay", r)]:
    (out/f"p5-{label}.txt").write_text(text, encoding="utf8", newline="\n")
print("Verified", len(names), "axiom reports.", r.splitlines()[0])

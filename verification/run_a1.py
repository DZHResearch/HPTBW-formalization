"""Run with lake env python verification/run_a1.py. Preserve committed evidence."""
from pathlib import Path
import os
import subprocess
import sys

out = Path(".lake/a1-clean")
out.mkdir(parents=True, exist_ok=True)
lib = (out/"lib").resolve()
env = dict(os.environ, PYTHONIOENCODING="utf-8")
paths = [s for s in env["LEAN_PATH"].split(os.pathsep) if s and not (Path(s)/"HPTBW").exists()]
env["LEAN_PATH"] = os.pathsep.join([str(lib), *paths])
lean = ["lean", "-j2", "-s65536"]

def log(name, args):
    path = out/("a1-" + name + ".txt")
    with path.open("wb") as f:
        subprocess.run(args, stdout=f, stderr=subprocess.STDOUT, check=True, env=env)
    print("Wrote", path, flush=True)

log("build", [sys.executable, "verification/a1_build.py"])
log("audit", lean + ["verification/A1Audit.lean"])
log("replay", lean + ["--run", "verification/A1Replay.lean"])
subprocess.run([sys.executable, "verification/a1_verify.py", str(out)], check=True, env=env)

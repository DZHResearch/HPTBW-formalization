"""Rebuild and check the full local dependency closure in a Lake environment.

    lake env python verification/run_unified.py

Archived evidence remains untouched. The Lean output directory is the
active Lake build tree. Do not run another build against it concurrently.
"""
import subprocess
import sys
from pathlib import Path

out = Path(".lake/unified-results")
out.mkdir(parents=True, exist_ok=True)

def run(label, command):
    transcript = out / ("unified-" + label + ".txt")
    print("Running", label, "->", transcript, flush=True)
    with transcript.open("wb") as log:
        subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, check=True)

run("build", [sys.executable, "verification/unified_build.py", "--all"])
lean = ["lean", "-j2", "-s65536"]
run("audit", lean + ["verification/UnifiedAudit.lean"])
run("replay", lean + ["--run", "verification/UnifiedReplay.lean"])
subprocess.run([sys.executable, "verification/unified_verify.py", str(out)], check=True)

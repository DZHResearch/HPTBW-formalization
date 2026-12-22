"""Run from the repository root with lake env python verification/check_axioms.py."""
import re
import subprocess
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
audit = Path("verification/Audit.lean")
expected = re.findall(r"^#print axioms (\S+)$", audit.read_text(encoding="utf-8"), re.M)
required = {"HPTBW.Paper." + name for name in
            ("p1", "explicit_growth", "spectral_pair", "any_wavenumber")}
required.update({"HPTBW.Physical.any_wavenumber", "HPTBW.Physical.spectral_pair", "HPTBW.Physical.branch_equivalence", "HPTBW.Physical.spectrum_iff"})
if not required.issubset(expected):
    raise SystemExit("Missing a principal theorem in Audit.lean")
result = subprocess.run(["lean", str(audit)], stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT, encoding="utf-8")
print(result.stdout, end="")
result.check_returncode()
rows = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout, re.M)
if sorted(name for name, _ in rows) != sorted(expected):
    raise SystemExit("Incomplete or unexpected axiom report")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, names in rows:
    extra = {s.strip() for s in names.split(",")} - allowed
    if extra:
        raise SystemExit(f"{name} uses unexpected axioms {extra}")
print(f"Checked {len(rows)} declarations against the standard axiom list.")

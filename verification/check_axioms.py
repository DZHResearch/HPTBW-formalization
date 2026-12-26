"""Run from the repository root with lake env python3 verification/check_axioms.py."""
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VERIFY = ROOT / "verification"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BRANCH = 'p4'
CORE = (
    "HPTBW.AllOp.general_isola",
    "HPTBW.AllOp.sixth_isola",
    "HPTBW.AllOp.fifth_isola",
    "HPTBW.AllOp.sixth_measured",
    "HPTBW.Depth.moving_zero",
    "HPTBW.Depth.moving_neutral",
    "HPTBW.AllOp.exceptional_isola",
)
BASELINE = {"HPTBW.Paper." + n for n in
            ("p1", "explicit_growth", "spectral_pair", "any_wavenumber")}
BASELINE.update("HPTBW.Physical." + n for n in
                ("any_wavenumber", "spectral_pair", "branch_equivalence", "spectrum_iff"))


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def targets(config, source):
    require(sorted(config["theorem_names"]) == sorted(CORE),
            "Comparator targets differ from the branch theorem list")
    require(sorted(config["permitted_axioms"]) == sorted(ALLOWED),
            "Comparator axiom policy differs from the standard allowlist")
    commands = ["import HPTBW"] + ["#print axioms " + name for name in CORE]
    require(source.split() == "\n".join(commands).split(),
            "TheoremAudit.lean must check every core theorem exactly once")


def parse(output, expected):
    rows = {}
    for match in re.finditer(
        r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
        output, re.M
    ):
        name, raw = match.groups()
        require(name not in rows, f"Duplicate axiom report for {name}")
        axioms = {a.strip() for a in raw.split(",")} if raw else set()
        extra = axioms - ALLOWED
        require(not extra, f"{name} uses unexpected axioms {sorted(extra)}")
        rows[name] = sorted(axioms)
    missing, extra = set(expected) - rows.keys(), rows.keys() - set(expected)
    require(not missing and not extra and len(rows) == len(expected),
            f"Incomplete axiom audit: missing {sorted(missing)}, unexpected {sorted(extra)}")
    return rows


def run(file, expected):
    result = subprocess.run(["lean", "-s65536", str(file)], cwd=ROOT, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8")
    print(result.stdout, end="")
    result.check_returncode()
    return parse(result.stdout, expected)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    baseline = VERIFY / "Audit.lean"
    core = VERIFY / "TheoremAudit.lean"
    cfg = json.loads((VERIFY / "comparator.json").read_text(encoding="utf-8"))
    targets(cfg, core.read_text(encoding="utf-8"))
    if os.getenv("GITHUB_ACTIONS") == "true" and os.getenv("GITHUB_EVENT_NAME") == "push":
        require(os.environ["GITHUB_REF_NAME"] == BRANCH, "Incorrect audit for this branch")
    names = re.findall(r"^#print axioms (\S+)$", baseline.read_text(encoding="utf-8"), re.M)
    require(len(set(names)) == len(names) == 104 and BASELINE.issubset(names),
            "Expected the 104 distinct baseline declarations including all principal P1 results")
    base = run(baseline, names)
    arcs = VERIFY / "ArcAudit.lean"
    arc_names = re.findall(r"^#print axioms (\S+)$", arcs.read_text(encoding="utf-8"), re.M)
    require(len(set(arc_names)) == len(arc_names) == 76 and set(CORE).issubset(arc_names),
            "Expected the 76 arc declarations including all P4 targets")
    arc_rows = run(arcs, arc_names)
    rows = run(core, CORE)
    lines = [f"### Theorem axiom audit · {BRANCH}", "",
             f"Baseline: {len(base)} declarations. Arcs: {len(arc_rows)}. Core: {len(rows)} theorems. "
             f"Distinct declarations: {len(base.keys() | arc_rows.keys() | rows.keys())}.", "",
             "| Theorem | Transitive axioms | Result |", "| --- | --- | --- |"]
    for name, axioms in rows.items():
        deps = ", ".join(f"`{a}`" for a in axioms) or "None"
        lines.append(f"| `{name}` | {deps} | Pass |")
    report = "\n".join(lines) + "\n"
    print(report)
    if os.getenv("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as out:
            out.write(report)


if __name__ == "__main__":
    main()

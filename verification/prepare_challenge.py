"""Build a separate Comparator reference tree from the signed pre-merge snapshots.

Only module imports are rewritten. ArcMain is pinned to its original revision.
The 26 new modules are taken from the last flat-layout p4 revision.
Earlier mathematical dependencies are shared with the solution, as before.
Run from the repository root in a fresh checkout.
"""
from pathlib import Path
import re
import subprocess


ARC = "46165d8e564e2228c76db4ddffabf120197a6834"
BASE = "862c2bdf8b7bea5b7e181d61d991484f7f06685a"
DEPTH = "12325f3710026d9fe40479c87c017bab57aa0fc9"


def git(*args):
    return subprocess.check_output(["git", *args], encoding="utf-8")


def prepare(out):
    shared = {}
    for path in Path("HPTBW").rglob("*.lean"):
        if path.stem in shared:
            raise ValueError(f"Ambiguous module name {path.stem}")
        shared[path.stem] = ".".join(path.with_suffix("").parts)
    added = git("diff", "--diff-filter=A", "--name-only", BASE, DEPTH, "--", "HPTBW/").splitlines()
    if len(added) != 26:
        raise ValueError("Unexpected p4 reference tree")
    frozen = {Path(path).stem: git("show", f"{DEPTH}:{path}") for path in added}
    frozen["ArcMain"] = git("show", f"{ARC}:HPTBW/ArcMain.lean")

    def rewrite(match):
        name = match[1]
        return "import " + ("Challenge." + name if name in frozen else shared[name])

    directory = out / "Challenge"
    directory.mkdir()
    for name, source in frozen.items():
        text = re.sub(r"^import HPTBW\.(\w+)$", rewrite, source, flags=re.M)
        (directory / (name + ".lean")).write_text(text, encoding="utf-8")
    root = git("show", f"{DEPTH}:HPTBW.lean")
    with (out / "Challenge.lean").open("x", encoding="utf-8") as target:
        target.write(re.sub(r"^import HPTBW\.(\w+)$", rewrite, root, flags=re.M))
    print(f"Prepared {len(frozen)} Comparator reference modules from {ARC} and {DEPTH}")


if __name__ == "__main__":
    prepare(Path("."))

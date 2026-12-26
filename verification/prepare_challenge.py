"""Build a separate Comparator reference tree from signed proof snapshots.

Only module imports are rewritten. ArcMain is pinned to its original revision.
The 26 degeneracy modules are taken from the last flat-layout p4 revision.
The nine neutrality modules use a later, pinned revision. The only shared
source change in DepthWave exposes its existing parametric fixed point.
Earlier mathematical dependencies are shared with the solution, as before.
Run from the repository root in a fresh checkout.
"""
from pathlib import Path
import re
import subprocess


ARC = "46165d8e564e2228c76db4ddffabf120197a6834"
BASE = "862c2bdf8b7bea5b7e181d61d991484f7f06685a"
DEPTH = "12325f3710026d9fe40479c87c017bab57aa0fc9"

NEUTRAL = "7f14338bef0467f60d56c61d6c65bbfa5f73133f"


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

    paths = git("ls-tree", "-r", "--name-only", NEUTRAL, "--", "HPTBW/Depth").splitlines()
    neutral = [p for p in paths if Path(p).match("Neutral*.lean")]
    if len(neutral) != 8:
        raise ValueError("Unexpected neutrality reference tree")
    for path in neutral + ["HPTBW/MovingNeutral.lean"]:
        frozen[Path(path).stem] = git("show", f"{NEUTRAL}:{path}")
    wave = git("show", f"{NEUTRAL}:HPTBW/Depth/DepthWave.lean")
    exposed = frozen["DepthWave"].replace("private theorem parametric_fixed",
                                          "theorem parametric_fixed", 1)

    def rewrite(match):
        name = match[1]
        return "import " + ("Challenge." + name if name in frozen else shared[name])

    imports = r"^import HPTBW\.(?:\w+\.)*(\w+)$"

    def remap(text):
        return re.sub(imports, rewrite, text, flags=re.M)

    if remap(wave) != remap(exposed):
        raise ValueError("Unexpected change to the fixed-point proof")
    frozen["DepthWave"] = wave
    directory = out / "Challenge"
    directory.mkdir()
    for name, source in frozen.items():
        text = remap(source)
        (directory / (name + ".lean")).write_text(text, encoding="utf-8")
    root = git("show", f"{NEUTRAL}:HPTBW.lean")
    with (out / "Challenge.lean").open("x", encoding="utf-8") as target:
        target.write(remap(root))
    print(f"Prepared {len(frozen)} Comparator reference modules from {ARC}, {DEPTH} and {NEUTRAL}")


if __name__ == "__main__":
    prepare(Path("."))

"""Write generated Lean code while retaining the module's mathematical overview."""
import re


def write_generated(path, code):
    imports = re.match(r"(?:import [^\n]+\n)+", code)
    if not imports:
        raise ValueError(f"Expected Lean imports: {path}")
    if path.exists():
        old = path.read_text(encoding="utf8")
        header = re.match(r"(?:import [^\n]+\n)+(\n/-!\n.*?\n-/\n)", old, re.S)
        if header:
            code = code[:imports.end()] + header[1] + code[imports.end():]
    path.write_text(code, encoding="utf8", newline="\n")

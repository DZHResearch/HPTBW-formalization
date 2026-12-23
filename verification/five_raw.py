"""Name the existing P3Formula let-bindings for local algebra checks."""
from pathlib import Path
import re
root=Path(__file__).resolve().parents[1]/'HPTBW'
vsrc=(root/'P3Formula.lean').read_text(encoding='utf8').split('def b5Core')[1]
defs=re.findall(r'let v(\d+) : ℝ := (.*)',vsrc)
assert len(defs)==815
out=['''import HPTBW.FiveData
noncomputable section
namespace HPTBW.Five.Raw
set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
def x (a : ℝ) := P3.loc a
def t (a : ℝ) := Real.tanh a
def y (a : ℝ) := Real.tanh (a * P3.loc a)
def s (a : ℝ) := s0 a
''']
for i,v in defs:
    term=re.sub(r'\b(v\d+|[xtys])\b',r'(\1 a)',v)
    out.append(f'def v{i} (a : ℝ) : ℝ := {term}')
out.append('''
theorem cubic (a : ℝ) : P3.b3 a = v499 a := by rfl
theorem quintic (a : ℝ) : P3.b5 a = v814 a := by rfl
end HPTBW.Five.Raw
''')
(root/'FiveRaw.lean').write_text('\n'.join(out),encoding='utf8',newline='\n')

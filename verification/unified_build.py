"""Rebuild modules after the p4 coefficient checkpoint, in dependency order.
Run under lake env. Pass --all for a fresh project rebuild with pinned dependencies."""
from pathlib import Path
import concurrent.futures as cf, sys, re, hashlib, subprocess, os, time
from graphlib import TopologicalSorter
base=Path('.lake/build/lib/lean')
root=Path('.lake/unified-build')
root.mkdir(parents=True,exist_ok=True)
files={f.stem:f for f in Path('HPTBW').glob('*.lean')}
files.update({n:Path(n+'.lean') for n in ['Conjecture','Physical']})
deps={n:set(re.findall(r'^import (?:HPTBW\.)?(\w+)\s*$',f.read_text(encoding='utf8'),re.M)) & files.keys() for n,f in files.items()}
def closure(initial):
 s=set(initial)
 while True:
  old=len(s)
  for n in list(s):s.update(deps[n])
  if old==len(s):return s
selected=closure(re.findall(r'^import HPTBW\.(\w+)',Path('verification/UnifiedAudit.lean').read_text(encoding='utf8'),re.M))
if '--all' not in sys.argv:
 selected={n for n in selected if n.startswith(('General','Slice','Six','Leading','AllOp','Morse','Center','Peak','Discriminant','SchurS','ResonanceB','ResonanceI','ResonanceD','P3Secant','P3Isolation','P3Notebook','P3Correspondence','P3Signed','P3Original','PhysicalPeak','PhysicalRate','IslandLaw','HighOrder','QuarticLaw'))}

ts=TopologicalSorter({n:deps[n]&selected for n in selected})
ts.prepare()
def build(n):
 f=files[n]; out=(base/f).with_suffix('.olean')
 out.parent.mkdir(exist_ok=True,parents=True)
 sha=hashlib.sha256(f.read_bytes()).hexdigest()
 with (root/(n+'.log')).open('wb') as ff:
  r=subprocess.run(['lean','-j2','-s65536','-o',str(out),str(f)],stdout=ff,stderr=subprocess.STDOUT)
 if r.returncode or sha!=hashlib.sha256(f.read_bytes()).hexdigest():raise RuntimeError(n)
 print(sha,f.as_posix(),flush=True)
 return n
with cf.ThreadPoolExecutor(max_workers=5) as pool:
 tasks=set()
 while ts.is_active():
  tasks.update(pool.submit(build,n) for n in ts.get_ready())
  done,tasks=cf.wait(tasks,return_when=cf.FIRST_COMPLETED)
  ts.done(*(t.result() for t in done))
print('OK',len(selected),'project source files')

"""Run with lake env python verification/run_arcs.py.
Rebuild all project modules. The historical unified manifest predates the source reorganization.
Results and freshly built project oleans live under .lake/arc-results.
"""
from pathlib import Path
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import os
import re
import subprocess
import sys

v = Path('verification')
root = Path('.lake/arc-results')
lib = root / 'lib'
lib.mkdir(parents=True, exist_ok=True)
os.environ['LEAN_PATH'] = str(lib.absolute()) + os.pathsep + os.environ.get('LEAN_PATH', '')
lean = ['lean', '-j2', '-s65536']
files = {p.stem:p for p in Path('HPTBW').rglob('*.lean')}
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def execute(path, command):
    with path.open('wb') as output:
        subprocess.run(command, stdout=output, stderr=subprocess.STDOUT, check=True)

deps = {}
def visit(n):
    if n in deps:
        return
    deps[n] = set(re.findall(r'^import HPTBW\.(?:\w+\.)*(\w+)\s*$',
                  files[n].read_text(encoding='utf-8-sig'), re.M)) & files.keys()
    for d in deps[n]:
        visit(d)
visit('ArcSolvability')
visit('MovingZero')
visit('ExceptionalIsland')
visit('P3Original')
order = TopologicalSorter(deps)
order.prepare()
def build(n):
    p = files[n]
    dest = (lib/p).with_suffix('.olean')
    dest.parent.mkdir(parents=True, exist_ok=True)
    sha = digest(p)
    execute(root/(n+'.log'), lean + ['-o',str(dest),str(p)])
    action = 'built'
    if sha != digest(p):
        raise ValueError('source changed: '+n)
    return n,action,sha,p.as_posix()

with ThreadPoolExecutor(max_workers=4) as pool, (root/'arc-build.txt').open(
        'w', encoding='utf8',newline='\n') as log:
    jobs = set()
    while order.is_active():
        jobs.update(pool.submit(build,n) for n in order.get_ready())
        done,jobs = wait(jobs, return_when=FIRST_COMPLETED)
        for job in done:
            n,action,h,f = job.result()
            print(action,h,f,file=log,flush=True)
            if action == 'built':
                print('Compiled',f,flush=True)
            order.done(n)
print('Auditing and replaying',len(deps),'modules',flush=True)
execute(root/'arc-audit.txt', lean+[str(v/'ArcAudit.lean')])
execute(root/'arc-replay.txt', lean+['--run',str(v/'ArcReplay.lean')])
subprocess.run([sys.executable, str(v/'arc_verify.py'), str(root)], check=True)

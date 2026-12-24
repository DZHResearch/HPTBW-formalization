"""Recompile the new modules in topological order. Run in the project root
after building the older imports. Use lake env python verification/five_build.py.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
from subprocess import run, PIPE, STDOUT
import hashlib
import re
import sys

output = Path('.lake/build/lib/lean/HPTBW/Instability/Quintic')
output.mkdir(exist_ok=True, parents=True)
sources = {p.stem:p for p in Path('HPTBW/Instability/Quintic').glob('Five*.lean')}
deps = {n:set(re.findall(r'^import HPTBW\.Instability\.Quintic\.(Five\w+)',p.read_text(encoding='utf8'),re.M))
        for n,p in sources.items()}
def digest(p):
    return hashlib.sha256(p.read_bytes().replace(b'\r\n',b'\n')).hexdigest()
def compile_module(name):
    src = sources[name]
    result = run(['lean','-j2','-s65536','-o',(output/(name+'.olean')).as_posix(),src.as_posix()],
                 stdout=PIPE,stderr=STDOUT)
    if result.stdout:
        print(result.stdout.decode('utf8', errors='replace').rstrip(),flush=True)
    result.check_returncode()
    print('OK',name,digest(src),flush=True)

if __name__ == '__main__':
    print(run(['lean','--version'],capture_output=True,text=True,check=True).stdout.strip())
    print('Lean source SHA256 with LF line endings. Reusing earlier project and library imports.')
    pending = set(sources)
    done = set()
    jobs = {}
    workers = int(sys.argv[1]) if len(sys.argv)>1 else 3
    with ThreadPoolExecutor(workers) as pool:
        while pending or jobs:
            for n in sorted(pending):
                if len(jobs) < workers and deps[n] <= done:
                    jobs[pool.submit(compile_module,n)] = n
                    pending.remove(n)
            if not jobs:
                raise RuntimeError(pending)
            for job in wait(jobs,return_when=FIRST_COMPLETED).done:
                job.result()
                done.add(jobs.pop(job))
    print('Compiled',len(done),'modules successfully.')

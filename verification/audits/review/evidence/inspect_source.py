"""Run in evidence/ with the release directory and the output of Trace.lean as arguments."""
from pathlib import Path
import sys, re, hashlib, json, collections
root,trace=map(Path,sys.argv[1:])
def save(fn,s):
    Path(fn).write_text(s,encoding='utf8',newline='\n')
manifest=(root/'verification/SHA256SUMS').read_text(encoding='utf8')
for row in manifest.splitlines():
    h,f=row.split('  ',1)
    assert hashlib.sha256((root/f).read_bytes()).hexdigest()==h,f
files=sorted(list((root/'HPTBW').glob('*.lean')))
assert len(files)==259
src={'.'.join(f.relative_to(root).with_suffix('').parts):f.read_text('utf8') for f in files}
rx=r'(?m)^(?:(?:noncomputable|private|protected|partial|opaque)\s+)*(?:def|abbrev|theorem|lemma|structure|instance|inductive)\s+([^\s(:{]+)'
info={}
for m,s in src.items():
    lean=re.sub(r'/-.*?-/|--[^\n]*','',s,flags=re.S)
    assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by|run_tac|run_cmd)\b',lean),m
    dec=[(s.count('\n',0,d.start())+1,d[1]) for d in re.finditer(rx,s)]
    info[m]={'lines':len(s.splitlines()),'declarations':dec,'imports':re.findall(r'(?m)^import (\S+)',s)}
    assert dec,m
save('coverage.json',json.dumps(info,ensure_ascii=False,indent=1))
seen=set()
def visit(m,parents):
    assert m not in parents,m
    if m in seen:return
    for i in info[m]['imports']:
        if i in info:visit(i,parents+[m])
    seen.add(m)
for m in src:visit(m,[])
raw=trace.read_text(encoding='utf-8-sig').splitlines()
assert raw[-1]=="'HPTBW.Physical.any_wavenumber' depends on axioms: [propext, Classical.choice, Quot.sound]"
graph={};mods={}
for l in raw[:-1]:
    m,name,t,p=l.split('\t')
    assert m in src and name not in graph
    graph[name]=set(filter(None,(t+'|'+p).split('|')))
    mods[name]=m
start='HPTBW.Physical.any_wavenumber'
dist={start:0}; q=collections.deque([start])
while q:
    k=q.popleft()
    for j in graph[k]:
        if j not in dist:
            dist[j]=dist[k]+1;q.append(j)
assert set(dist)==set(graph)
save('dependencies.tsv','module\tname\ttype_edges\tvalue_or_constructor_edges\n'+'\n'.join(raw[:-1])+'\n')
cycles=[];done=set()
def walk(n,path):
    if n in path:
        cycles.append(path[path.index(n):]+[n]);return
    if n in done:return
    for j in sorted(graph[n]):walk(j,path+[n])
    done.add(n)
walk(start,[])
save('cycles.txt','\n'.join(' -> '.join(c) for c in cycles)+'\n')
idx=['# 从主声明可达的项目依赖','', '每个文件名指向冻结源码。数字为到主声明的最短边数。表内包括 elaborator 生成的辅助常量。完整直接边见 [TSV](dependencies.tsv)，项目中的全部声明索引见 [coverage.json](coverage.json)。外部库在此处作为信任边界。','']
for m in sorted(src,key=lambda m:(min([dist[n] for n in graph if mods[n]==m] or [999]),m)):
    path=m.replace('.','/')+'.lean'
    idx+=['## ['+m+'](../../github/HPTBW-Physical/'+path+')','']
    subset=sorted((dist[n],n) for n in graph if mods[n]==m)
    idx+=['- '+str(d)+' `'+n+'`' for d,n in subset] or ['不在此证明项的传递闭包中。']
    idx.append('')
save('Index.md','\n'.join(idx))
print('manifest',len(manifest.splitlines()),hashlib.sha256((root/'verification/SHA256SUMS').read_bytes()).hexdigest())
print('modules',len(src),'source lines',sum(x['lines'] for x in info.values()),'import DAG OK')
print('reachable modules',len(set(mods.values())),'constants',len(graph),'distinct directed edges',sum(map(len,graph.values())),'back edges',len(cycles))
print('unused',sorted(set(src)-set(mods.values())))
print(raw[-1])

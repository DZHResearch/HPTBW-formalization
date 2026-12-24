"""Generate elementary finite jet identities, each checked in Lean."""
from generated_source import write_generated
from pathlib import Path
import re
base=Path('HPTBW/Instability/Quintic')
def write(name,s):
    write_generated(base/('Five'+name+'.lean'), s+'\nend HPTBW.Five\n')
def header(*deps):
    return ''.join('import HPTBW.Instability.Quintic.Five'+d+'\n' for d in deps)+"""
noncomputable section
open Finset
namespace HPTBW.Five
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
attribute [local irreducible] etaC velC tauC
"""
def lit(i): return f'({i})' if i<0 else str(i)
def mode(i): return lit(-1-i)
def nm(i): return 'm'+str(-i) if i<0 else str(i)
def waves(n):
    for l in range(1,n+1):
        for t in range(-l,l+1,2): yield l,t
def add(xs):return ' + '.join(xs) or '0'
def lst(xs):return ','.join(dict.fromkeys(xs))
def expand():
    s=header('Rows')
    for m in range(1,6):
        ns=range(-m,m+1)
        s+=f"""
private theorem ex{m} (f : ℤ → ℂ) :
    ∑ i ∈ Icc (-{m}:ℤ) {m}, f i = {add('f '+lit(i) for i in ns)} := by
  rw [show Icc (-{m}:ℤ) {m} = {{{lst(map(str,ns))}}} by ext i; simp; omega]
  norm_num
  ring
"""
    for n in range(6):
        for w in ['etaC','velC']:
            eq=add(f'({w} a {l} {abs(t)}:ℂ) * h {n-l} (j - {lit(t)})' for l,t in waves(n))
            zs=[f'{w}_parity a (n:={l}) (j:={lit(t)}) (by decide)' for l in range(1,n+1) for t in range(-l+1,l,2)]
            s+=f"""
theorem cv{w}{n} (a : ℝ) (h : Seq) (j : ℤ) :
    cv ({w} a) h j {n} = {eq} := by
  norm_num only [cv,sum_range_succ,sum_range_zero,ex1,ex2,ex3,ex4,ex5,
    {lst(zs+[w+'_neg','Complex.ofReal_zero','zero_mul','zero_add','add_zero'])}]
{("  ring" if n>=2 else "")}
"""
        us=add((f'(u{m} a c j:ℂ)' if m<5 else '(z / (q0 a j:ℂ))')+f' * h {n-m} j' for m in [2,4,5] if m<=n)
        ms=add(f'(mass a c χ j {m}:ℂ) * h {n-m} j' for m in [2,4] if m<=n)
        s+=f"""
theorem dlU{n} (a : ℝ) (c : Center) (z : ℂ) (h : Seq) (j : ℤ) :
    dl (uj a c j z) h j {n} = {us} := by
  norm_num [dl,sum_range_succ,uj]

theorem dlM{n} (a : ℝ) (c : Center) (χ : ℤ → ℝ) (h : Seq) (j : ℤ) :
    dl (fun l => (mass a c χ j l:ℂ)) h j {n} = {ms} := by
  norm_num [dl,sum_range_succ,mass,kj,tauC_odd a (n:=1) (by decide),
    tauC_odd a (n:=3) (by decide),tauC_odd a (n:=5) (by decide)]
"""
    s+="""
theorem m2 (a : ℝ) (c : Center) (χ : ℤ → ℝ) (j : ℤ) :
    mass a c χ j 2 = kp a (q0 a j)*c.d + tauC a 2*scaledK a (q0 a j) := by
  norm_num [mass,sum_range_succ,kj]

theorem m4 (a : ℝ) (c : Center) (χ : ℤ → ℝ) (j : ℤ) :
    mass a c χ j 4 = kp a (q0 a j)*c.D + χ j*c.d^2 +
      tauC a 2*(kp a (q0 a j)*c.d) + tauC a 4*scaledK a (q0 a j) := by
  norm_num [mass,sum_range_succ,kj]
"""
    write('Expand',s)
expand()
def coeff(t,k,n,i):return 'c'+str(k)+t+str(n)+'i'+nm(i)
def value(t,k,n,i):return '('+coeff(t,k,n,i)+' a'+(' χ' if t=='L' and n==4 else '')+')'
def inside(k,n,i):return abs(i-k)<=n and (n-i+k)%2==0
def effect(k,n,i,t):
    # Real paths except the probing variable entering first in order five.
    j=mode(i)
    def row(x,l,p):
        if not inside(k,l,p):return '0'
        if x=='h' and p in [0,3]:return str(int(l==0 and p==k))
        return value(x,k,l,p)
    def mult(w,v):
        return '' if v=='0' else w if v=='1' else w+' * '+v
    def con(w,x):
        return [mult(f'{w} a {l} {abs(b)}',row(x,n-l,i+b)) for l,b in waves(n)]
    def diag(w,x):
        return [mult(f'{w}{l}r a '+('χ ' if w=='g' and l==4 else '')+j,row(x,n-l,i)) for l in [2,4] if l<=n]
    def sm(xs):return '('+add(x for x in xs if x)+')'
    dt=f'(1-u0 a {j})'
    top=sm(diag('u','h')+con('velC','h')+con('etaC','r'))
    if t=='r':return f'{mult(dt,row("h",n,i)) or "0"} - {top}'
    bot=sm(diag('g','h')+diag('u','r')+con('velC','r'))
    return f'{dt} * {top} + {bot}'
nodes={0:[(0,0),(1,-1),(1,1),(2,-2),(2,0),(2,2),(3,-1),(3,1),(3,3),(4,2),(4,4),(4,0),(5,3),(5,0)],
       3:[(0,3),(1,2),(1,4),(2,1),(2,3),(2,5),(3,2),(3,4),(4,3),(5,3)]}
def paths():
    s=header('Expand','RawSym')+"""
open Raw
def center (a D F : ℝ) : Center := ⟨v425 a,D,v420 a,F⟩
def u2r (a : ℝ) := u2 a (center a 0 0)
def u4r (a : ℝ) := u4 a (center a 0 0)
def g2r (a : ℝ) (j : ℤ) := kp a (q0 a j)*v425 a + tauC a 2*scaledK a (q0 a j)
def g4r (a : ℝ) (χ : ℤ → ℝ) (j : ℤ) := mass a (center a 0 0) χ j 4
"""
    for k in nodes:
        for n,i in nodes[k]:
            for t in ['h','r','L']:
                if t=='h' and i in [0,3] or t=='r' and (n>=5 or n==4 and i==k) or t=='L' and (i not in [0,3] or n in [0,5] and i==k):continue
                extra=' (χ : ℤ → ℝ)' if t=='L' and n==4 else ''
                expr=effect(k,n,i,t)
                if t=='h':expr='-('+expr+') / gap a '+mode(i)
                s+=f'def {coeff(t,k,n,i)} (a : ℝ){extra} : ℝ :=\n  {expr}\n'
    write('Paths',s)
    for k in nodes:
        s=header('Paths')+f"""
open Raw
set_option linter.unusedSectionVars false
variable {{a D F : ℝ}} {{z : ℂ}} {{χ : ℤ → ℝ}} (ha : 0 < a) (hx : 1/2 < P3.loc a)
    (v : Rows a (center a D F) χ {mode(k)} z)
include ha hx
"""
        for n,i in nodes[k]:
            j=mode(i)
            for t in ['h','r','L']:
                if t=='h' and (n>=5 or n==4 and i==k) or t=='r' and (n>=5 or n==4 and i==k) or t=='L' and i not in [0,3]:continue
                name=coeff(t,k,n,i)
                eq=value(t,k,n,i)
                if t=='h' and i in [0,3]:
                    s+=f"""
theorem eq{name} : v.h {n} {j} = {int(n==0 and i==k)} := by
  have h := v.bc {n} (by decide) {j}
  norm_num at h
  exact h
"""
                    continue
                if t=='L' and n==0:eq='0'
                if t=='L' and n==4:eq=f'({eq} + driftA a {j} * F + driftB a {j} * D)'
                rhs=f'({eq}:ℂ)' if n!=5 or i!=k else f'(driftA a {j}:ℂ)*z'
                first={'h':f'v.off ha hx {n} (by decide) {j} (by decide),Rows.force','r':f'v.top {n} (by decide) {j}','L':f'v.at_res ha {n} (by decide) {j} (by decide),Rows.force'}[t]
                s+=f"""
theorem eq{name} : v.{t} {n} {j} = {rhs} := by
  rw [{first}]
  norm_num only [dlU{n},dlM{n},cvetaC{n},cvvelC{n}]
"""
                refs=set((n-l,i+b) for l,b in waves(n))
                refs.update((n-l,i) for l in [2,4,5] if l<=n)
                sim=[]
                for l,p in sorted(refs):
                    if inside(k,l,p):
                        for q in 'hr':sim.append('eq'+coeff(q,k,l,p)+' ha hx v')
                    else:
                        tag='o'+str(l)+'i'+nm(p)
                        s+=f'  have {tag} := v.vanish ha hx {l} (by decide) {mode(p)} (by unfold Rows.away; decide) (by decide)\n'
                        sim.extend([tag+'.1',tag+'.2.1'])
                if t=='r':sim.append('eq'+coeff('h',k,n,i)+' ha hx v')
                if eq!='0' and not (n==5 and i==k):sim.append(name)
                if i==k and n in [4,5]:sim+=['driftB','driftA','P3.slope',coeff('r',k,0,k),'u0']
                sim+=['g2r','u2r','g4r','u4r','m2','m4','u4','u2','center','mul_zero','zero_mul','zero_add','add_zero']
                s+=f"""  simp only [{lst(sim)}]
{("" if n==0 and t=="L" else "  push_cast")}
{("" if n==0 and t=="L" else "  ring")}
"""
        write('Column'+str(k),s)
paths()
cut={14,29,63,91,113,156,46,425,420,240,249,258,259,264,159,168,169,174,285,288,297,298,303,333,336,345,346,351,181,199,208,209,214,368,376,385,386,391}
def edges(file,regex):
    return {n:re.findall(regex,e) for n,e in re.findall('def ('+regex+').*?:=\\s*([^\\n]+)',(base/file).read_text(encoding='utf8'))}
raw=edges('FiveRaw.lean',r'v[0-9]+')
pathsMap=edges('FivePaths.lean',r'c[03][hrL][0-9]im?[0-9]')
def deps(name,d,stop):
    if name in stop:return set()
    return {name}.union(*(deps(v,d,stop) for v in d[name]))
def algebra():
    s=header('Paths','WaveExplicit')+"""
open Raw
set_option maxHeartbeats 12000000
set_option linter.unusedVariables false
theorem toU (a : ℝ) (j : ℤ) : s0 a / q0 a j = u0 a j := rfl
theorem eta11 (a : ℝ) : etaC a 1 1 = 1/2 := by simp [etaC_one]
theorem eta31 (a : ℝ) : etaC a 3 1 = 0 := by simp [etaC_carrier a 3 (j:=1) (by decide)]
theorem vel11 (a : ℝ) : velC a 1 1 = 1/2 := by simp [velC_one]
"""
    records=[(0,2,0,322),(3,2,3,410),(0,1,-1,587),(0,1,1,477),(0,2,2,496),(0,3,3,499),(0,3,1,714),(0,4,2,782),(0,4,4,811),(0,5,3,814)]
    done={}
    for k,n,i,id in records:
        diag=k==i
        name=coeff('L' if i in [0,3] else 'h',k,n,i)
        p=sorted(deps(name,pathsMap,done))
        rawname='v'+str(id)
        d=sorted(deps(rawname,raw,{'v'+str(r) for r in cut}|set(done.values())),key=lambda v:int(v[1:]))
        eq=rawname+' a'
        if diag:eq+=f' + driftA a {mode(i)} * v420 a + driftB a {mode(i)} * v425 a'
        rws=['raw'+x+j for x in 'GKPU' for j in ['m','0','1','2','3','4']]
        qs=['rawQ'+j for j in ['m','0','1','2','3','4']]
        prev=['id'+v+' a ha' for v in done]
        if diag:p+=['driftB','driftA','P3.slope','toU']
        profiles=['profile'+v+' a ha' for v in ['20','22','33','42','44','53','T']]
        s+=f"""
theorem id{name} (a : ℝ) (ha : 0 < a) : {name} a =
    {eq} := by
  simp only [{lst(p+prev+['u2r','g2r','u2','center','vel11','vel20','vel22','vel31','vel33','vel42','vel44','vel53','eta11','eta31']+profiles+rws)}]
  simp only [{lst(qs+d)}]
  push_cast
  ring
"""
        if not diag:done[name]=rawname
        if id==499:
            write('Algebra',s)
            s=header('Algebra')+"""
open Raw
set_option maxHeartbeats 18000000
"""
    write('Quintic',s)
algebra()

"""Exact comparison with CDT, Zenodo 4637882. Python 3 + SymPy.
Run from the repository root with the path to the v1.0 zip or the p3 notebook.
Only reads three saved algebraic outputs. No Mathematica code is executed.
"""
import hashlib, re, sys, zipfile
from pathlib import Path
import sympy as sp

def check(test, label):
    if not test:
        raise ValueError(label)

def notebook(path):
    raw = Path(path).read_bytes()
    if zipfile.is_zipfile(path):
        with zipfile.ZipFile(path) as z:
            raw = z.read("rpac5130-hptbw_isola-334db95/hptbw_isolap3.nb")
    digest = hashlib.sha256(raw).hexdigest()
    check(digest == "b7640ce67e186c60f8b91d847213ea26ab8817e81cfd09f41c43c6c76d6c549f", digest)
    print("hptbw_isolap3.nb sha256", digest)
    lines = raw.decode().splitlines()
    return [read_cell('\n'.join(lines[i-1:j])) for i,j in
            [(12722,13066),(13332,14070),(15112,15982)]]

def read_cell(text):
    # Decode a fixed, hash-verified subset of Mathematica output boxes.
    check(text.startswith('Cell[BoxData[') and text.endswith('], "Output",'), "cell")
    text = text[len('Cell[BoxData['):-len('], "Output",')]
    tokens = re.findall(r'"[^"]*"|\w+Box|[^\s]', text)
    def take():
        return tokens.pop(0)
    def box():
        tag = take()
        if tag.startswith('"'):
            return tag[1:-1].replace('\\[','').replace(']','')
        if tag == 'RowBox':
            check(take() == '[' and take() == '{', tag)
            items = [box()]
            while take() == ',':
                items.append(box())
            check(take() == ']', tag)
            # A FractionBox next to a parenthesized factor is implicit multiplication.
            return ''.join(items).replace(')(', ')*(')
        check(take() == '[', tag)
        base = box()
        check(take() == ',', tag)
        sub = box()
        if tag in ('SubscriptBox','SubsuperscriptBox'):
            base += '_' + sub.replace(',','').replace('+','p').replace('-','d')
        if tag == 'SubsuperscriptBox':
            check(take() == ',', tag)
            sub = box()
        check(take() == ']', tag)
        if tag == 'FractionBox':
            return '((' + base + ')/(' + sub + '))'
        if tag in ('SuperscriptBox','SubsuperscriptBox'):
            return '(' + base + '**' + sub + ')'
        check(tag == 'SubscriptBox', tag)
        return base
    formula = re.sub(r'\)(?=\w)', ')*', box().replace(' ', '*'))
    check(not tokens and re.fullmatch('[a-zA-Z0-9_+*/()-]+',formula),formula)
    names = set(re.findall('[a-zA-Z][a-zA-Z0-9_]*',formula))
    return sp.sympify(formula,locals={n:sp.Symbol(n) for n in names})


a,c,x,w,l,h,N,B,U,V,t,y = sp.symbols("a c x w l h N B U V t y")
g = a*c
q = [x+i for i in range(4)]
r = [(i-w)/q[i] for i in range(4)]
K = {1:l**2/q[1]**2, 2:h**2/q[2]**2}
H = [0, sp.S.Half, N, B]
Vel = [0, sp.S.Half, U, V]

def column(order):
    # Physical velocity perturbation divided by c0. At this extremal harmonic
    # the use of c(e) instead of c0 cannot change any coefficient.
    z = [(1,r[order[0]])]
    for j,i in enumerate(order[1:],1):
        f = sum(Vel[j-d]*u + H[j-d]*v for d,(u,v) in enumerate(z))
        p = sum(Vel[j-d]*v for d,(u,v) in enumerate(z))
        R = r[i]*f+p
        if j == 3:
            return z[1], R
        u = -R/(K[i]-r[i]**2)
        z.append((u,r[i]*u-f))

def same(left,right,label):
    # Test by clearing denominators in a rational function field.
    delta = sp.together(left-right).as_numer_denom()[0]
    check(sp.expand(delta)==0,label)
    print("OK",label,flush=True)

def compare(path):
    sn,sm,curly = notebook(path)
    (am,bm),forward = column([0,1,2,3])
    (an,bn),reverse = column([3,2,1,0])
    data = dict(n=-4,m=-1,Mu_0=1-x,Alpha=a,c_0=c,Omega_m=-g*w,
        Omega_n=g*(w-3),Omega_1pn=-g*h,Omega_2pn=-g*l,Omega_d1pm=-g*l,
        N_22=N,N_33=B,U_22=c*U,U_33=c*V,CapitalAlpha_1d1pm=am,
        CapitalBeta_1d1pm=c*bm,A_11pn=an,B_11pn=c*bn)
    sub = {sp.Symbol(k):v for k,v in data.items()}
    same(forward,reverse,"two physical directions agree")
    targets = [-g*q[3]/r[3]*forward,-g*q[0]/r[0]*forward,g**2*x*q[3]*forward]
    for expr,goal,name in zip([sn,sm,curly],targets,["S_3n","S_3m","curlyS_3"]):
        value = expr.xreplace(sub)
        same(value,goal,name)
    return forward

def eval_lean(env,integer,cut=None):
    # Evaluate the exact straight-line program in P3Formula.lean. Only live nodes.
    code = Path(__file__).resolve().parents[1].joinpath('HPTBW/Certificates/Cubic/P3Formula.lean').read_text(encoding='utf8')
    core = code.split('def b3Core (a x t y s : ℝ) : ℝ :=\n')[1].split('\ndef b3 (a : ℝ)')[0].strip()
    check(core.endswith('\n  v499') and
          'b3Core a (loc a) (Real.tanh a) (Real.tanh (a*loc a)) (loc a + wave a (loc a))' in code,'b3')
    steps = dict(re.findall(r'let (v\d+) : ℝ := (.+)',core))
    check(len(steps)==500,'number of steps')
    def get(k):
        if k in env:
            return env[k]
        expr = steps[k]
        if expr.startswith('('):
            ans = integer(int(expr[1:].split()[0]))
        elif expr.endswith('⁻¹'):
            ans = integer(1)/get(expr[:-2])
        elif expr.startswith('-'):
            ans = -get(expr[1:])
        else:
            i,op,j = expr.split()
            check(op in ['+','*'],'operator')
            ans = get(i)+get(j) if op=='+' else get(i)*get(j)
        if cut and k in cut:
            target,new = cut[k]
            same(ans,target,k)
            ans = new
        env[k] = ans
        return ans
    return get('v499')

def lean_bridge(R):
    # Prove each substitution before abstracting the expression as a new variable.
    k2,k3 = sp.symbols("k2 k3")
    T = lambda z:(z+t)/(1+z*t)
    N2 = 3/(8*(1-k2))
    N3 = (5+4*k2)/(16*(1-k2)*(1-k3))
    U2 = (1+2*k2)/(8*(1-k2))
    U3 = (1+2*k2*k3+2*k2+4*k3)/(16*(1-k2)*(1-k3))
    same((3*N2/2-sp.S(1)/4)/(1-k3),N3,'A3c')
    same(N2-sp.S(1)/4,U2,"A5b")
    same(N3-N2+sp.S(1)/8,U3,"A5d")
    b3 = eval_lean(dict(a=a,x=x,t=t,y=y,s=x+w),sp.Integer,{
        'v26':(T(t)/(2*t),k2),'v60':(T(T(t))/(3*t),k3),
        'v29':(N2,N),'v63':((3*N/2-sp.S(1)/4)/(1-k3),B),
        'v288':(T(y)/(t*q[1]),K[1]),'v336':(T(T(y))/(t*q[2]),K[2])})
    same(b3,R.xreplace({U:N-sp.S(1)/4,V:B-N+sp.S(1)/8}),"b3Core = R")
    print("OK curlyS_3 = (a*c0)^2*x*(x+3)*b3")

if __name__ == '__main__':
    lean_bridge(compare(sys.argv[1]))

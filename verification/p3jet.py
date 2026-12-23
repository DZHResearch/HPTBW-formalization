"""HPT-BW. Real symmetric scalar pencil. No factorials in Taylor coefficients."""
from functools import lru_cache
from math import comb
from mpmath import mp as m

def jets(a,x,t,y,s,order=5,one=None):
    # Inputs t=tanh(a), y=tanh(a*x), s=x+w(x); generic exact field operations.
    if one is None: one = a*0+1
    @lru_cache(None)
    def add(z,j):
        if j==0: return z
        if j<0: return (z-t)/(1-z*t)
        w=add(z,j-1)
        return (w+t)/(1+w*t)
    def k(j):
        return a/t if j==0 else add(t*0,j)/(j*t)
    H={(1,1):one/2}
    def power(n,h,r):
        if h>n or abs(r)>n or (n-r)%2: return 0
        if h==1: return H.get((n,abs(r)),0)
        return sum(H.get((l,abs(j)),0)*power(n-l,h-1,r-j)
                   for l in range(1,n-h+2) for j in range(-l,l+1,2))
    def R(p,n,r):
        if not n: return one if not r else 0
        return sum((-1)**h*comb(p+h-1,h)*power(n,h,r) for h in range(1,n+1))
    def nl(n,r):
        return sum((-1)**(h+1)*(h+1)*power(n,h,r) for h in range(2,n+1))/2
    # K eta = T (1-R^2)/2.  T=C^2. Unneeded harmonics excluded by degree.
    for j in [0,2]:
        H[2,j]=nl(2,j)/(k(j)-1)
    T=-2*nl(3,1)
    H[3,3]=nl(3,3)/(k(3)-1)
    if order>=5:
        for j in [2,4]:
            H[4,j]=(nl(4,j)+T*(H.get((2,j),0)+nl(2,j)))/(k(j)-1)
        H[5,3]=(nl(5,3)+T*(H[3,3]+nl(3,3)))/(k(3)-1)
    # Use pencil divided by C^2. W=xi/C. shift q by d e^2 and W by f e^2.
    @lru_cache(None)
    def data(i):
        q=x+i
        z=add(y,i)
        K=z/(t*q)
        Kp=(a*(1-z*z)/t-K)/q
        u=s/q
        return q,K,Kp,u,K-(1-u)**2,2*(1-u)/q,Kp-2*(1-u)*u/q
    def base(i,j,n):
        u=data(i)[3]; v=data(j)[3]
        return -R(3,n,i-j)+(u+v)*R(2,n,i-j)-u*v*R(1,n,i-j)
    def diag(i):
        q,K,Kp,u,D,A,B=data(i)
        return base(i,i,2)-T*K-sum(base(i,j,1)**2/data(j)[4] for j in (i-1,i+1))
    A,B=data(0)[5:]
    U,V=data(3)[5:]
    l,r=diag(0),diag(3)
    det=A*V-B*U
    f=(B*r-V*l)/det
    d=(U*l-A*r)/det
    @lru_cache(None)
    def entry(i,j,n):
        val=base(i,j,n)
        if n<2 or abs(i-j)>n-2: return val
        q,K,Kp,u=data(i)[:4]
        p,_,_,v=data(j)[:4]
        du=(f-u*d)/q
        dv=(f-v*d)/p
        return val+((d*Kp-T*K) if i==j else 0)+(du+dv)*R(2,n-2,i-j)-(du*v+u*dv)*R(1,n-2,i-j)
    # Solve complement recursively for the column with v_0=1 and v_3=0.
    J=(-1,1,2,4)
    @lru_cache(None)
    def force(i,n):
        return entry(i,0,n)+sum(entry(i,j,n-l)*vec(j,l) for l in range(1,n)
            for j in J if abs(j)<=l and abs(i-j)<=n-l and (l-j)%2==0)
    def vec(j,n): return -force(j,n)/data(j)[4]
    out=dict(T2=T,d=d,f=f,xi2=f+s*T/2,det=det,A=A,U=U,b3=force(3,3))
    if order>=5: out['b5']=force(3,5)
    return out

def calc(a,order=5):
    t=m.tanh(a)
    w=lambda q:m.sqrt(q*m.tanh(a*q)/t)
    x=m.findroot(lambda q:w(q)+w(q+3)-3,(m.mpf('.7'),m.mpf('.9')))
    s=x+w(x)
    return dict(a=a,x=x,t=t,y=m.tanh(a*x),s=s,**jets(a,x,t,m.tanh(a*x),s,order))

def critical():
    return m.findroot(lambda a:calc(a,3)['b3'],('1.18','1.19'))
if __name__=='__main__':
    m.dps=85
    a=critical()
    J=calc(a)
    for key,value in J.items(): print(key,m.nstr(value,55))
    slope=m.diff(lambda z:calc(z,3)['b3'],a)
    print('db3/da',m.nstr(slope,45))
    print('alpha2',m.nstr(-J['b5']/slope,45))
    print('growth5',m.nstr(m.sqrt(-a*J['t']/(J['A']*J['U']))*abs(J['b5']),45))
    for z in ['1.1862','1.1863','1','2']:
        v=calc(m.mpf(z))
        print(z,'b3',m.nstr(v['b3'],15),'b5',m.nstr(v['b5'],15))

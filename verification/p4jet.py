"""Symmetric two-field reduction. Only paths with at most two excess orders."""
from functools import lru_cache
from mpmath import mp as m


def jets(a,x,t,y,s,p,extra=True,one=None):
    if one is None: one = a*0+1
    @lru_cache(None)
    def add(z,j):
        if j==0: return z
        assert j >= -1, "two-excess-order paths reach at most one mode to the left"
        if j==-1: return (z-t)/(1-z*t)
        w=add(z,j-1)
        return (w+t)/(1+w*t)
    def k(j):
        return a/t if j==0 else add(t*0,j)/(j*t)
    H={(1,1):one/2}
    V=H.copy()
    def conv(A,B,n,j):
        return sum(A.get((l,abs(r)),0)*B.get((n-l,abs(j-r)),0)
                   for l in range(1,n) for r in range(-l,l+1,2))
    def wave(n,j):
        u=conv(H,V,n,j)
        z=u+conv(V,V,n,j)/2
        if j==1:
            return -2*z
        h=(z+(tau*k(j)*H[n-2,j] if n>j else 0))/(1-k(j))
        H[n,j]=h
        V[n,j]=h-u
    for n in range(2,p+1+int(extra)): wave(n,n)
    if extra:
        # The second order mean has no tau contribution.
        H[2,0]=(conv(H,V,2,0)+conv(V,V,2,0)/2)/(1-k(0))
        V[2,0]=H[2,0]-conv(H,V,2,0)
        tau=wave(3,1)
        V[3,1]=-conv(H,V,3,1)
        for n in range(4,p+3): wave(n,n-2)
    @lru_cache(None)
    def data(i):
        q=x+i
        z=add(y,i)
        K=z/(t*q)
        u=s/q
        return q,K,u,1-u,K-(1-u)**2
    def kp(i):
        q,K=data(i)[:2]
        return (a*(1-add(y,i)**2)/t-K)/q
    def col(b,n,i,d=None,f=None):
        @lru_cache(None)
        def state(l,j):
            q,K,u,L,D=data(j)
            if l==0: return one,L,0
            N=P=0
            for r in range(l):
                for v in range(b-r,b+r+1,2):
                    if abs(j-v)>l-r: continue
                    h,w,_=state(r,v)
                    key=l-r,abs(j-v)
                    N+=V.get(key,0)*h+H.get(key,0)*w
                    P+=V.get(key,0)*w
                    if key==(2,0):
                        du=0 if d is None else (f-u*d)/q
                        dk=tau*K if d is None else tau*K+d*kp(j)
                        N+=du*h
                        P+=du*w+dk*h
            F=L*N+P
            h=0 if j in (0,p) else -F/D
            return h,L*h-N,F
        return state(n,i)[2]
    lead=col(0,p,p)
    if not extra: return lead
    def diag(i):
        q,K,u,L,D=data(i)
        A=2*L/q
        return A,kp(i)-u*A,col(i,2,i)
    A,B,l=diag(0)
    U,W,r=diag(p)
    det=A*W-B*U
    f=(B*r-W*l)/det
    d=(U*l-A*r)/det
    return lead,col(0,p+2,p,d,f),d,f,A,U


def calc(a,p=4,extra=True):
    t=m.tanh(a)
    w=lambda q:m.sqrt(q*m.tanh(a*q)/t)
    x=m.findroot(lambda q:w(q)+w(q+p)-p,(0,p*p),solver='bisect',maxsteps=400)
    return x,jets(a,x,t,m.tanh(a*x),x+w(x),p,extra)


if __name__=='__main__':
    m.dps=65
    for p in range(3,5):
        prev=None
        for j in range(1,26):
            a=m.mpf(j)/10
            x,b=calc(a,p,False)
            if prev is not None and prev*b<0:
                root=m.findroot(lambda a:calc(a,p,False)[1],(a-m.mpf('.1'),a))
                x,(res,c,d,f,A,U)=calc(root,p)
                print(p,*[m.nstr(z,32) for z in (root,x,res,c,d,f,abs(c)*m.sqrt(-root*m.tanh(root)/(A*U)))],flush=True)
            prev=b

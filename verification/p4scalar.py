"""Independent fixed-point enclosure via the scalar pencil after eliminating velocity.
Only Python integer arithmetic is used for the inequalities. No code from p4jet.
Run with python verification/p4scalar.py (assertions enabled).
"""
from functools import cache
from math import comb, isqrt

D = 10**60
def ceildiv(x,y):
    return -((-x)//y)

class I:
    def __init__(self,l,h):
        assert type(l)==type(h)==int and l<=h
        self.l,self.h=l,h
    def __add__(self,r):
        r=iv(r)
        return I(self.l+r.l,self.h+r.h)
    __radd__=__add__
    def __neg__(self): return I(-self.h,-self.l)
    def __sub__(self,r): return self+(-r)
    def __rsub__(self,r): return -self+r
    def __mul__(self,r):
        r=iv(r)
        ends=[x*y for x in (self.l,self.h) for y in (r.l,r.h)]
        return I(min(ends)//D,ceildiv(max(ends),D))
    __rmul__=__mul__
    def __truediv__(self,r):
        r=iv(r)
        assert r.l*r.h>0
        return self*I(D*D//r.h,ceildiv(D*D,r.l))
    def __rtruediv__(self,r): return iv(r)/self
    def sqrt(self):
        assert self.l>=0
        return I(isqrt(self.l*D),isqrt(self.h*D)+1)
    def __str__(self):
        def decimal(n):
            return ('-' if n<0 else '')+str(abs(n)//D)+'.'+str(abs(n)%D).zfill(60)
        return '['+decimal(self.l)+', '+decimal(self.h)+']'

def iv(x): return x if isinstance(x,I) else I(x*D,x*D)

def th(x):
    # exp(2x), sum through degree 160, tail bounded by twice term 161.
    z=x*2
    assert 0<=z.l<=z.h<=12*D
    term=total=iv(1)
    for j in range(1,161):
        term=term*z/j
        total+=term
    total+=I(0,(2*term*z/161).h)
    return (total-1)/(total+1)

def check(a,x):
    t=th(a)
    def w(q): return (q*th(a*q)/t).sqrt()
    def balance(q): return w(q)+w(q+4)-4
    assert balance(I(x.l,x.l)).h<0<balance(I(x.h,x.h)).l
    s=x+w(x)
    def K(q): return th(a*q)/(t*q)
    H={(1,-1):iv(1)/2,(1,1):iv(1)/2}
    @cache
    def power(n,j,k):
        if abs(j)>n or n<k: return iv(0)
        if k==1: return H[n,j]
        return sum(H[l,r]*power(n-l,j-r,k-1)
                   for l in range(1,n-k+2) for r in range(-l,l+1,2))
    def nonlinear(n,j):
        return sum((-1)**(k+1)*(k+1)*power(n,j,k) for k in range(2,n+1))/2
    # K eta = C^2 (1-(1+eta)^(-2))/2. Only C^2 through order 2 is needed.
    for n in range(2,7):
        if n==3: T=-2*nonlinear(3,1)
        for j in range(n%2,n+1,2):
            if j==1:
                value=iv(0)
            else:
                z=nonlinear(n,j)
                if n>=4 and j<=n-2:
                    z+=T*(H[n-2,j]+nonlinear(n-2,j))
                value=z/((K(j) if j else a/t)-1)
            H[n,-j]=H[n,j]=value
    @cache
    def R(k,n,j):
        if n==0: return iv(int(j==0))
        return sum((-1)**h*comb(k+h-1,h)*power(n,j,h) for h in range(1,n+1))
    @cache
    def data(i):
        q=x+i
        u=s/q
        k=K(q)
        b=th(a*q)
        kp=(a*(1-b*b)/t-k)/q
        A=2*(1-u)/q
        return u,k,kp,k-(1-u)*(1-u),A,kp-A*u
    def base(i,j,n):
        u,v=data(i)[0],data(j)[0]
        return -R(3,n,i-j)+(u+v)*R(2,n,i-j)-u*v*R(1,n,i-j)
    def diag(i):
        _,k,_,_,A,B=data(i)
        ell=base(i,i,2)-T*k-sum(base(i,j,1)*base(j,i,1)/data(j)[3] for j in (i-1,i+1))
        return A,B,ell
    A,B,l=diag(0)
    U,W,r=diag(4)
    d=(U*l-A*r)/(A*W-B*U)
    f=(B*r-W*l)/(A*W-B*U)
    @cache
    def entry(i,j,n):
        b=base(i,j,n)
        if abs(i-j)>n-2: return b
        u,k,kp=data(i)[:3]
        v=data(j)[0]
        du=(f-u*d)/(x+i)
        dv=(f-v*d)/(x+j)
        return b+(d*kp-T*k if i==j else 0)+(du+dv)*R(2,n-2,i-j)-(du*v+u*dv)*R(1,n-2,i-j)
    @cache
    def force(i,n):
        return entry(i,0,n)-sum(entry(i,j,n-l)*force(j,l)/data(j)[3]
            for j in (-1,1,2,3,5) for l in range(abs(j),n,2) if abs(i-j)<=n-l)
    b,c=force(4,4),force(4,6)
    return b,c,c*(-a*t/(A*U)).sqrt()

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    l=77617355837558051*10**43
    h=77617355837558052*10**43
    for a in [l,h]:
        lo,hi=12*D//10,13*D//10
        t=th(I(a,a))
        def w(q): return (q*th(I(a,a)*q)/t).sqrt()
        while hi-lo>10**20:
            m=(lo+hi)//2
            q=I(m,m)
            z=w(q)+w(q+4)-4
            if z.h<0: lo=m
            elif z.l>0: hi=m
            else: break
        b,_,_=check(I(a,a),I(lo,hi))
        print('b4 at',I(a,a),b)
        assert b.h<0 if a==l else b.l>0
    _,c,growth=check(I(l,h),I(12116253775780348*10**44,12116253775780356*10**44))
    print('b6 on interval',c)
    print('growth coefficient at a zero',growth)
    assert 48620062*10**52<c.l<=c.h<48620067*10**52
    assert 5993828*10**53<growth.l<=growth.h<5993830*10**53

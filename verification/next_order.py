"""External interval check of the scalar p+2 recursion in docs/Degeneracy.md.
The seed values are search hints. Only the integer verifications below
decide acceptance. This does not count all positive roots.
"""
from functools import cache
from math import comb
from p4scalar import I, D, iv, th as small_tanh
from mpmath import mp
tanh, sqrt = mp.tanh, mp.sqrt
def val(p,a):
    T=tanh(a)
    def w(x): return sqrt(x*tanh(a*x)/T)
    lo, hi = mp.mpf(0), mp.mpf(p*p)
    for _ in range(9):
        q = (lo+hi)/2
        if w(q)+w(q+p) < p:
            lo = q
        else:
            hi = q
    x=mp.findroot(lambda q:w(q)+w(q+p)-p,(lo,hi))
    s=x+w(x)
    H,V=[0,.5],[0,.5]
    for n in range(2,p+1):
        J=sum(H[n-j]*V[j] for j in range(1,n))
        H.append((J+sum(V[n-j]*V[j] for j in range(1,n))/2)/(1-tanh(a*n)/(T*n)))
        V.append(H[-1]-J)
    h,v=[1],[1-s/x]
    for n in range(1,p+1):
        L=1-s/(x+n)
        N=sum(V[n-j]*h[j]+H[n-j]*v[j] for j in range(n))
        b=L*N+sum(V[n-j]*v[j] for j in range(n))
        if n==p: return b,x
        h.append(-b/(tanh(a*(x+n))/(T*(x+n))-L*L))
        v.append(L*h[-1]-N)

# Signed argument and repeated doubling keep exp arguments within the
# domain of p4scalar.th. All arithmetic from here to the output is outward.
def th(q):
    if q.l != q.h:
        return I(th(I(q.l,q.l)).l,th(I(q.h,q.h)).h)
    if q.h < 0:
        return -th(-q)
    assert 0 <= q.l
    if q.h <= 6*D:
        return small_tanh(q)
    z = th(q/2)
    return 2*z/(1+z*z)


def coefficients(p,a,x):
    t=th(a)
    def w(q): return (q*th(a*q)/t).sqrt()
    def balance(q): return w(q)+w(q+p)-p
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
    for n in range(2,p+3):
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
    U,W,r=diag(p)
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
    others = [-1, *range(1,p), p+1]
    @cache
    def force(i,n):
        return entry(i,0,n)-sum(entry(i,j,n-l)*force(j,l)/data(j)[3]
            for j in others for l in range(abs(j),n,2) if abs(i-j)<=n-l)
    b,c=force(p,p),force(p,p+2)
    return b,c


seeds = {
    3: ['1.1862'],
    4: ['0.77617','1.46733'],
    5: ['0.58998','1.00885','1.80200'],
    6: ['0.47927','0.78668','1.25341','2.12044'],
    7: ['0.40480','0.65032','0.98677','1.47929','2.42011'],
    8: ['0.35092','0.55655','0.82246','1.16959','1.68872','2.70691'],
}


def box(p,seed):
    approx = mp.mpf(seed)
    a = mp.findroot(lambda a:val(p,a)[0],(approx,approx+mp.mpf('0.00001')))
    def scaled(t):
        return int(t*D)
    def bracket(t,k):
        return I(scaled(t)-10**k,scaled(t)+10**k)
    # Bracket the two endpoint collisions separately. Their boxes can be
    # far narrower than the interval in alpha.
    A = bracket(a,30)
    X = bracket(val(p,a)[1],33)
    assert A.l > 0 and X.l > 0 and not (X.l <= D <= X.h)
    ends = []
    for i in (A.l,A.h):
        x = bracket(val(p,mp.mpf(i)/D)[1],11)
        b,_ = coefficients(p,I(i,i),x)
        ends.append(b)
    assert ends[0].h < 0 < ends[1].l or ends[1].h < 0 < ends[0].l
    b,c = coefficients(p,A,X)
    assert b.l <= 0 <= b.h and c.l*c.h > 0
    return A,X,ends[0],ends[1],c


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    mp.dps = 85
    print('p  depth  collision_x  b_left  b_right  b_next')
    for p,starts in seeds.items():
        last = 0
        for seed in starts:
            args = box(p,seed)
            assert args[0].l > last
            last = args[0].h
            print(p,*args,flush=True)

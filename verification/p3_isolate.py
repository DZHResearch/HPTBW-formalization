"""Certified local isolation using integer interval arithmetic on the Lean source."""
from math import isqrt
from fractions import Fraction
from p3_cdt import eval_lean, check

D = 10**40

class Interval:
    # [lo / D, hi / D]. Every endpoint operation uses integers.
    def __init__(self, lo, hi):
        check(type(lo) is int and type(hi) is int and lo <= hi, "endpoints")
        self.lo, self.hi = lo, hi
    def __add__(self,z):
        return Interval(self.lo+z.lo,self.hi+z.hi)
    def __neg__(self):
        return Interval(-self.hi,-self.lo)
    def __sub__(self,z):
        return self+(-z)
    def __mul__(self,z):
        p = [i*j for i in (self.lo,self.hi) for j in (z.lo,z.hi)]
        return Interval(min(p)//D,-(-max(p)//D))
    def __truediv__(self,z):
        check(z.lo*z.hi>0,"division at 0")
        return self*Interval(D**2//z.hi,-((-D**2)//z.lo))
    def sqrt(self):
        return Interval(isqrt(self.lo*D),isqrt(self.hi*D)+1)
    def tanh(self):
        # For z in [0,10], sum to degree 96. Tail <= 2 * term 97.
        if self.lo != self.hi:
            return Interval(Interval(self.lo,self.lo).tanh().lo,
                            Interval(self.hi,self.hi).tanh().hi)
        z = self+self
        check(0 <= z.lo and z.hi <= 10*D,"exp domain")
        p = e = one
        for i in range(1,97):
            p = p*z/point(i)
            e = e+p
        e = e+Interval(0,2*(p*z/point(97)).hi)
        return (e-one)/(e+one)
    def show(self,k=10):
        def fmt(z):
            return ('-' if z<0 else '') + str(abs(z)//10**k)+'.'+str(abs(z)%10**k).zfill(k)
        step = D//10**k
        return '['+fmt(self.lo//step)+', '+fmt(-(-self.hi//step))+']'

def point(n):
    v = Fraction(n)*D
    check(v.denominator==1,'not on grid')
    return Interval(v.numerator,v.numerator)
one,zero = point(1),point(0)

class Jet:
    def __init__(self,v,d=zero):
        self.v,self.d = v,d
    def __add__(self,z):
        return Jet(self.v+z.v,self.d+z.d)
    def __neg__(self):
        return Jet(-self.v,-self.d)
    def __sub__(self,z):
        return self+(-z)
    def __mul__(self,z):
        return Jet(self.v*z.v,self.d*z.v+self.v*z.d)
    def __truediv__(self,z):
        v = self.v/z.v
        return Jet(v,(self.d-v*z.d)/z.v)
    def sqrt(self):
        u = self.v.sqrt()
        return Jet(u,self.d/(u+u))
    def tanh(self):
        u = self.v.tanh()
        return Jet(u,(one-u*u)*self.d)

def num(i):
    return Jet(point(i))

def wave(a,x):
    return (x*(a*x).tanh()/a.tanh()).sqrt()

def balance(a,x):
    return wave(a,x)+wave(a,x+num(3))-num(3)

def locate(A):
    # Keep two certified endpoints, stopping when the midpoint is undecidable.
    lo,hi = point('0.8').lo,point('0.83').hi
    def test(k):
        return balance(Jet(A),Jet(Interval(k,k))).v
    check(test(lo).hi<0 and test(hi).lo>0,"root bracket")
    for _ in range(110):
        mid = (lo+hi)//2
        b = test(mid)
        if b.hi<0:
            lo=mid
        elif b.lo>0:
            hi=mid
        else:
            if A.lo != A.hi:
                # Find a much closer pair of endpoints on each side of mid.
                left,right = mid,mid
                for _ in range(10):
                    k=(lo+left)//2
                    if test(k).hi<0:
                        lo=k
                    else:
                        left=k
                    k=(hi+right)//2
                    if test(k).lo>0:
                        hi=k
                    else:
                        right=k
            break
    return Interval(lo,hi)

def cubic(A, X):
    a = Jet(A,one)
    Fa = balance(a,Jet(X)).d
    Fx = balance(Jet(A),Jet(X,one)).d
    check(Fx.lo>0,"implicit derivative")
    x = Jet(X,-Fa/Fx)
    w = wave(a,x)
    env = dict(a=a,x=x,t=a.tanh(),y=(a*x).tanh(),s=x+w)
    b = eval_lean(env,num)
    for k in ('v27','v61','v303','v351'):
        check(env[k].v.hi < 0 or env[k].v.lo > 0, k)
    return b, a*a.tanh()*x*(x+num(3))*b

def certify(parts):
    L,R = point("1.18615").lo,point("1.18630").hi
    check((R-L)%parts==0,'subdivision')
    width=(R-L)//parts
    db,ds,roots = [],[],[]
    for start in range(L,R,width):
        A = Interval(start,start+width)
        X = locate(A)
        b,s = cubic(A,X)
        db.append(b.d)
        ds.append(s.d)
        roots.append(X)
    def hull(xs):
        return Interval(min(i.lo for i in xs),max(i.hi for i in xs))
    print("parts",parts,"on [1.18615, 1.18630]")
    for name,vals in [('x',roots),("b3'",db),("S3'",ds)]:
        print(name,hull(vals).show())
    check(hull(ds).lo>0 and hull(db).lo>0,"monotonicity")
    for z,sign in [('1.1862',-1),('1.18620113369987074534516',-1),
                   ('1.18620113369987074534517',1)]:
        A = point(z)
        b,s = cubic(A,locate(A))
        print("S3("+z+")",s.v.show(28))
        check((s.v*point(sign)).lo>0,"sign")
    print("Unique simple root in (1.18620113369987074534516, 1.18620113369987074534517)")

def comment_test():
    # Apply each of the two errors in the commented substitution recipe
    # to the signed expression, using the generic column identity.
    a = Interval(point('1.18620113369987074534516').lo,
                 point('1.18620113369987074534517').hi)
    x = locate(a)
    t = a.tanh()
    K = lambda q:(a*q).tanh()/(q*t)
    w = (x*x*K(x)).sqrt()
    q = [x+point(i) for i in range(4)]
    r = [(point(i)-w)/q[i] for i in range(4)]
    two,three,four,eight = map(point,(2,3,4,8))
    u,v = K(two),K(three)
    for double_N, square_C in [(False,False),(True,False),(False,True),(True,True)]:
        k,j = (u*u*t/a,v*v*t/a) if square_C else (u,v)
        N = three/(eight*(one-u))
        U = (one+two*u)/(eight*(one-u))
        denom = point(16)*(one-k)*(one-j)
        H = [zero,one/two,N+N if double_N else N,(point(5)+four*k)/denom]
        V = [zero,one/two,U,(one+two*k*j+two*k+four*j)/denom]
        z = [(one,r[0])]
        for i in range(1,4):
            f = p = zero
            for d,(h,b) in enumerate(z):
                f = f+V[i-d]*h+H[i-d]*b
                p = p+V[i-d]*b
            R = r[i]*f+p
            if i<3:
                h = -R/(K(q[i])-r[i]*r[i])
                z.append((h,r[i]*h-f))
        s = a*t*x*q[3]*R
        print("double N22",double_N,"replace Cj by Cj^2",square_C,"S3",s.show(12))
        check(s.lo>0 if double_N or square_C else s.lo<=0<=s.hi,'comment control')

if __name__ == '__main__':
    certify(32)
    comment_test()

"""Independent rational identities for the referee's proof. Requires SymPy."""
import sympy as S
x,u,T,sigma,r=S.symbols("x u T sigma r")
y,z,s=x+2,x+1,x+u
a,b=(2-u)/y,-u/x
D=S.diag
I=S.eye(2)
def check(name,e):
    assert S.cancel(e)==0, (name,S.factor(e))
    print("PASS",name)
# T = tanh(alpha)^2, r = tanh(alpha*x)/tanh(alpha).
step=lambda k:(1+k)/(1+T*k)
eq=(step(step(r))-(2-u)**2/y).subs(r,u**2/x)
tau=S.factor(S.solve(S.cancel(eq).as_numer_denom()[0],T)[0])
check("tanh elimination",tau-s**2/((1-u)*(2*x+3*u**2-u**3)))
K=S.factor(step(u**2/x).subs(T,tau)/z)
E,V=S.symbols("E V")
sol=S.solve([E-V-S.Rational(1,4),V-E/(1+tau)-S.Rational(1,8)],(E,V))
first=lambda q: -q*S.Matrix([[1,1],[0,1]])/2
second=lambda q: -q*S.Matrix([[V,E],[0,V]]).subs(sol)
H=lambda q,k:q*S.Matrix([[1,-1],[-k,1]])
G=(s*I-H(z,K)).inv().applyfunc(S.factor)
check("middle resolvent",G[0,1]-1/(z*(K-((1-u)/z)**2)))
def entry(q,i,j):
    P=S.Matrix([[1,1/i]])/2
    v=S.Matrix([1,j])
    check("resonant root "+str(q), (H(q,i**2)*S.Matrix([1,i]))[0]-s)
    return S.factor((P*(second(q)+first(q)*G*first(z))*v)[0])
nm,mn=entry(y,a,b),entry(x,b,a)
F=S.factor(2*a*nm/y)
check("reciprocal projections",F-2*b*mn/x)
check("time-normalized squared growth",-nm*mn-(x*y*F)**2/(4*u*(2-u)))
N=S.Poly(S.cancel(F*8*x*(1-u)*s*y),x)
B=N.nth(2)
L=2-4*u+u**2
R=S.Poly(N.as_expr()-9*u**4*(L-x)-2*(1-u)*(x-u**2)**2*(x+2*u**2),x)
assert R.degree()==2
h=1-2*u
check("positive leading coefficient",4*B-(h**4+4*h**3+9*h**2+22*h+12))
c=R.nth(1)
P=S.cancel(-S.discriminant(R.as_expr(),x)/(u**2*h))
# Use sigma = u/(1-2u) to recover the homogeneous coefficients.
poly=S.Poly(S.cancel((1+2*sigma)**8*P.subs(u,sigma/(1+2*sigma))),sigma)
weights=[poly.nth(i) for i in range(9)]
assert all(v>0 for v in weights)
check("certificate",4*B*R.as_expr()-(2*B*x+c)**2-u**2*h*sum(v*u**i*h**(8-i) for i,v in enumerate(weights)))
print("SymPy",S.__version__)
print("N =",N.as_expr())
print("linear =",c)
print("weights =",weights)

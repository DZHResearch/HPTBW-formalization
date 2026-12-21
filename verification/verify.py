"""Exact algebra for HPT-BW, no floating point or root search. Python + SymPy."""
from sympy import Matrix, Rational as Q, cancel, eye, symbols

x, u, T = symbols("x u T")   # T = tanh(alpha)^2
y, z, s = x+2, x+1, x+u
a, b = (2-u)/y, -u/x
r, w = u**2/x, (2-u)**2/y
H = 2*x + 3*u**2 - u**3
J = x*(u**2-2*u+2)+u**2
Ts = s**2/((1-u)*H)
K = (1+r)/(z*(1+T*r))
Ks = (1-u)*H/(z*J)
d = (1-u)/z
D = 2*(1-u)*s**2/(z**2*J)
E = 3*(1+T)/(8*T)
Es = 3*(u**2*(2-u)**2+x*y)/(8*s**2)

def check(label, expr):
    if cancel(expr) != 0:
        raise ArithmeticError(label)
    print("OK", label)

check("tanh addition", w*(1+T+2*T*r)-2-(1+T)*r
      -2*((1-u)*H*T-s**2)/(x*y))
check("K", K.subs(T,Ts)-Ks)
check("middle gap", Ks-d**2-D)
check("second harmonic", E.subs(T,Ts)-Es)

# Work in H = L/(-i*g) after scaling the second coordinate by c0.
U = Matrix([[1,1],[0,1]])
M = Matrix([[Es-Q(1,4),Es],[0,Es-Q(1,4)]])
H0 = z*Matrix([[1,-1],[-Ks,1]])
G = Matrix([[d,1],[Ks,d]])/(z*D)
for i, v in enumerate((s*eye(2)-H0)*G-eye(2)):
    check("inverse "+str(i), v)
V = -M+z*U*G*U/4
B = 4*u**4-16*u**3+27*u**2-28*u+12
N = (2*(1-u)*x**3+B*x**2+(-8*u**5+48*u**4-92*u**3+74*u**2-24*u)*x
     +3*u**6-26*u**5+74*u**4-76*u**3+24*u**2)
F = N/(8*x*(1-u)*s*y)
for label, p, t, q in [("n", y, a, b), ("m", x, b, a)]:
    proj = (Matrix([[1,1/t]])*p*V*Matrix([1,q]))[0]/2
    check("projected "+label, proj-p*F/(2*t))

h = 1-2*u
C = -14*u**5+63*u**4-92*u**3+74*u**2-24*u
coeffs = [576,7584,42300,130968,246068,286208,199959,76158,12096]
P = sum(c*h**(8-i)*u**i for i,c in enumerate(coeffs))
check("B positive",4*B-h**4-4*h**3-9*h**2-22*h-12)
check("certificate",4*B*(N-9*u**4*(2-4*u+u**2-x)
      -2*(1-u)*(x-u**2)**2*(x+2*u**2))-(2*B*x+C)**2-u**2*h*P)

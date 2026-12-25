"""Depth drift and physical scaling. From the p4 repository root:
python verification/depth_drift.py [--galerkin]
The interval calculation uses the fixed-depth Lean expressions. Finite
amplitude values are independent numerical diagnostics, not enclosures.
"""
from pathlib import Path
import re
import sys
from p3_isolate import Interval, point, one, locate, cubic, check
from p3direct import check as galerkin
from mpmath import mp


def fifth(a, x):
    """Read the quintic straight-line expression without executing source."""
    t = a.tanh()
    y = (a*x).tanh()
    values = dict(a=a, x=x, t=t, y=y, s=x+(x*y/t).sqrt())
    src = (Path(__file__).resolve().parents[1]/'HPTBW/Certificates/Cubic/P3Formula.lean').read_text(encoding='utf8')
    body = src.split('def b5Core (a x t y s : ℝ) : ℝ :=\n')[1].split('\ndef b5 (a : ℝ)')[0]
    check(body.strip().endswith('\n  v814') and
          'b5Core a (loc a) (Real.tanh a) (Real.tanh (a*loc a)) (loc a + wave a (loc a))' in src,
          'quintic format')
    steps = re.findall(r'let (v\d+) : ℝ := (.+)', body)
    check(len(steps) == 815, 'quintic length')
    for i, (key, expr) in enumerate(steps):
        check(key == 'v'+str(i), 'step order')
        if re.fullmatch(r'\(-?\d+ : ℤ\)', expr):
            v = point(expr[1:].split()[0])
        elif expr.endswith('⁻¹'):
            v = one / values[expr[:-2]]
        elif expr.startswith('-'):
            v = -values[expr[1:]]
        else:
            l, op, r = expr.split()
            check(op in ('+', '*'), 'quintic operator')
            v = values[l]+values[r] if op == '+' else values[l]*values[r]
        values[key] = v
    return values['v814']


def bounds():
    l, r = (point('1.1862011336998707453451'+i) for i in ('6','7'))
    check(cubic(l, locate(l))[0].v.hi < 0 < cubic(r, locate(r))[0].v.lo, 'root bracket')
    a = Interval(l.lo, r.hi)
    x = locate(a)
    b = cubic(a,x)[0].d
    c = fifth(a,x)
    t = a.tanh()
    def w(q):
        return (q*(a*q).tanh()/t).sqrt()
    def dw(q):
        y = (a*q).tanh()
        return (y+a*q*(one-y*y))/(point(2)*t*w(q))
    X = x + point(3)
    denom = (point(4)*w(x)*w(X)/(x*x*X*X)).sqrt()
    rate = (a*t).sqrt()*c/denom
    width = point(4)*c/(denom*(dw(x)+dw(X)))
    check(b.lo > 0 and c.lo > 0, 'signs')
    for name, value in [('alpha3',a),('x',x),('b3prime',b),('b5',c),
                        ('drift',-c/b),('max',rate),('full_width',width)]:
        print(name, value.show(23 if name == 'alpha3' else 14))
    print('Figure 6 amplitudes: leading terms ONLY (no finite-e remainder bound)')
    print('epsilon   delta_alpha   max_at_alpha3   width_at_alpha3')
    for k in range(4,0,-1):
        e = point(k)/point(4000)
        e2 = e*e
        e5 = e2*e2*e
        print(e.show(5), (-(c/b)*e2).show(16), (rate*e5).show(24), (width*e5).show(24))


def numerical():
    mp.dps = 65
    a = mp.mpf('1.186201133699870745345160919056128134646807461425452522')
    print('Galerkin diagnostics: N e root drift/e^2 beta(a3)/e^5 |beta(root)/e^3| diag')
    for n,k in [(5,4),(6,4),(5,3),(5,2),(5,1)]:
        e = mp.mpf(k)/4000
        def val(x):
            z = galerkin(x,e,n)
            check(z[-1] < mp.mpf('1e-38'), 'diagonal residual')
            return z
        # Secant in the divided coupling, not in an absolute growth rate.
        z0 = val(a)
        l, fl = a, z0[2]
        r = a - e**2
        for _ in range(8):
            z = val(r)
            if abs(z[2]) < mp.mpf('1e-26'):
                break
            l, r, fl = r, r-z[2]*(r-l)/(z[2]-fl), z[2]
        else:
            raise ArithmeticError('secant convergence')
        print(n, *[mp.nstr(t,18) for t in (e,r,(r-a)/e**2,z0[3],abs(z[2]),z[-1])],flush=True)


if __name__ == '__main__':
    bounds()
    if '--galerkin' in sys.argv:
        numerical()

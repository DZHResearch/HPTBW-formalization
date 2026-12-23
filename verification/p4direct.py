"""Independent non-rigorous Galerkin check, solving both original fields at finite e."""
from mpmath import mp as m

def check(a,e,N):
    t=m.tanh(a)
    K=lambda q: m.tanh(a*q)/(t*q) if q else a/t
    F=lambda q: q*m.sqrt(K(q))
    x=m.findroot(lambda q:F(q)+F(q+4)-4,'1.21')
    s=x+F(x)
    def wave(*args):
        C=args[-1]
        eta=list(args[:N+1]); U=args[N+1:-1]
        def conv(v,w,j):
            return sum(v[abs(j-k)]*w[abs(k)] for k in range(j-N,N+1))
        return ([C*eta[j]-U[j]-conv(eta,U,j) for j in range(N+1)] +
                [C*U[j]-K(j)*eta[j]-conv(U,U,j)/2 for j in range(N+1)]+[2*eta[1]-e])
    guess=([0,e/2]+[0]*(N-1))*2+[1]
    sol=list(m.findroot(wave,guess,tol=m.mpf('1e-52')))
    C=sol[-1]; eta=sol[:N+1]; U=sol[N+1:-1]
    modes=list(range(-N,5+N))
    idx=[(0,0),(0,4)]+[(k,j) for k in range(2) for j in modes if k or j not in (0,4)]
    def schur(X,W):
        def element(i,j):
            k,p=idx[i]; l,q=idx[j]; b=abs(p-q)
            if b>N: return 0
            if k+l==0: return K(X+p) if p==q else 0
            if k+l==2: return (p==q)+eta[b]
            return U[b]+(C*(W/(X+p)-1) if p==q else 0)
        M=m.matrix([[element(i,j) for j in range(len(idx))] for i in range(len(idx))])
        B=M[:2,:2]
        for j in range(2):
            B[:,j]=B[:,j]-M[:2,2:]*m.lu_solve(M[2:,2:],M[2:,j])
        return B/C**2
    def diagonal(X,W):
        S=schur(X,W)
        return S[0,0],S[1,1]
    X,W=m.findroot(diagonal,(x,s),tol=m.mpf('1e-45'))
    S=schur(X,W)
    return [(X-x)/e**2,(W-s)/e**2,S[0,1]/e**4,S[0,1]/e**6,max(abs(S[0,0]),abs(S[1,1]))]

if __name__=='__main__':
    m.dps=82
    print('a e N    d    f    B/e^4    B/e^6    diag residual')
    for a in [m.mpf('0.77617355837558051492955370985676'),m.mpf(1)]:
        for e,N in [('0.001',6),('0.0001',7),('0.00001',8)]:
            print(m.nstr(a,17),e,N,*[m.nstr(r,16) for r in check(a,m.mpf(e),N)],flush=True)

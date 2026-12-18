"""Finite examples and algebra for the subdivision representation.

Python 3.11+ standard library. Uses fractions for tie tests and determinants,
high precision decimals for payoffs involving logarithms. These examples
check implementations and stated special cases. They do not replace the
arguments about all mechanisms in the accompanying notes.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from itertools import combinations
from functools import cache
getcontext().prec=68
zero,one,half=D(0),D(1),D('0.5')
tol=D('1e-52')

def dec(x):
    return D(x.numerator)/x.denominator if isinstance(x,F) else D(x)
def dot(a,b):
    return sum(dec(i)*dec(j) for i,j in zip(a,b))
def close(a,b):
    assert abs(a-b)<tol,(a,b)
def alltypes(n,den):
    for bars in combinations(range(1,den),n-1):
        yield tuple(F(j-i,den) for i,j in zip((0,)+bars,bars+(den,)))
def sub(a,S):
    return sum((a[i] for i in S),F())
def hz(z,t):
    return 1+z*(t-F(1,2))
def score(z,a,b,S):
    return (sub(a,S)-sub(b,S))/hz(z,sub(b,S))
def winners(z,a,b):
    I=range(len(a))
    ix=sorted(I,key=lambda j:a[j]/b[j],reverse=True)
    M=max(score(z,a,b,ix[:k]) for k in range(len(a)+1))
    T=1+z*M
    must=[i for i in I if a[i]>T*b[i]]
    free=[i for i in I if a[i]==T*b[i]]
    found={tuple(sorted(must+list(U))) for k in range(len(free)+1)
           for U in combinations(free,k)}
    actual={U for k in range(len(a)+1) for U in combinations(I,k) if score(z,a,b,U)==M}
    assert actual==found
    return sorted(found),M

def gains(z,M):
    w=dec(z);m=dec(M)
    if not z:
        return m*m/2,m*m/2
    r=1+w*m
    return (r-1-r.ln())/(w*w),(r.ln()+1/r-1)/(w*w)
@cache
def kernel(z,a,b):
    best,M=winners(z,a,b)
    U,V=gains(z,M)
    top=1/hz(z,F(0))
    plus,minus=gains(z,top)
    norm=1/(1-z*z/4)
    close(plus+minus,dec(norm))
    results=[]
    for S in best:
        t=sub(a,S);s=sub(b,S)
        slope=(t-s)/(hz(z,t)*hz(z,s))
        close(dec(slope*(t-s)),U+V)
        # Intercept from the truthful integral. Each vector is an admissible
        # allocation at the utility it promises, even for a tied cut.
        offset=minus+U-dec(slope*t)
        x=tuple((offset+dec(slope)*(i in S))/dec(norm) for i in range(len(a)))
        assert min(x)>-tol and max(x)<1+tol
        close(dot(a,x),(minus+U)/dec(norm))
        close(1-dot(b,x),(plus+V)/dec(norm))
        results.append(x)
    return tuple(results)

def determinant(matrix):
    n=len(matrix)
    if not n:
        return F(1)
    return sum((-1)**j * matrix[0][j] * determinant([r[:j]+r[j+1:] for r in matrix[1:]])
               for j in range(n))
def det_test():
    pts=[F(-1,4),F(0),F(1,4)]
    matrix=[[F(12,13)*(1+(x*x+x*y+y*y)/3) for y in pts] for x in pts]
    for I in combinations(range(3),2):
        assert determinant([[matrix[i][j] for j in I] for i in I])>=0
    assert determinant(matrix)==-F(1,35152)

def test_feasibility():
    poles=[F(t,4) for t in (-7,-4,-1,0,1,4,7)]
    types=list(alltypes(3,6))
    for a in types:
        for b in types:
            d=sum(abs(x-y) for x,y in zip(a,b))/2
            for z in poles:
                X=kernel(z,a,b)
                actual=dot(a,X[0])-dot(b,X[0])
                Y=kernel(-z,a,b)
                other=dot(a,Y[0])-dot(b,Y[0])
                bound=dec(d*d*(1-z*z/4)/(1-d*d*z*z/4))
                assert (actual+other)/2+tol>=bound
                for c in types:
                    for X1 in kernel(z,c,b):
                        assert dot(a,X[0])+tol>=dot(a,X1)
                    for X2 in kernel(z,a,c):
                        assert dot(b,X[0])<=dot(b,X2)+tol
                # Refine the middle item into unequal proportional pieces.
                split=lambda r:(r[0],r[1]/3,2*r[1]/3,r[2])
                XS=kernel(z,split(a),split(b))
                close(dot(split(a),XS[0]),dot(a,X[0]))
                close(dot(split(b),XS[0]),dot(b,X[0]))
    a=(F(99,100),F(1,100));b=(F(89,100),F(11,100))
    def tot(z):
        X=kernel(F(z),a,b)[0]
        return dot(a,X)-dot(b,X)
    print(f"At .99 vs .89 the equal gain rule gives {tot(0):.6f} and paired ratios give {(tot(-1)+tot(1))/2:.6f}.")
    assert (tot(-1)+tot(1))/2>tot(0)
    for j in range(1,10):
        d=F(j,10)
        a=((1+d)/2,(1-d)/2)
        for z in poles:
            X=kernel(z,a,a[::-1])[0]
            close(dot(a,X)-dot(a[::-1],X),dec(d*d*(1-z*z/4)/(1-d*d*z*z/4)))

def test_chart():
    # H(s)=c*s*(1-s). The optimized tangent, the inverse chart,
    # radial identity and both normalized payoff gradients.
    for c in (F(1,3),F(2,3)):
        for i in range(1,100):
            s=F(i,100)
            H=c*s*(1-s); Hp=c*(1-2*s)
            M=H+(F(1,2)-s)*Hp
            z=Hp/M
            R=1+z*M
            assert R==1+Hp and H==M*hz(z,s)
            assert -2<z<2
            dR=-2*c
            dM=(F(1,2)-s)*dR
            assert F(1,2)-dM/dR==s
            assert (2*M/R-z*M*M/(R*R))/(M/R)==1+1/R
            assert (M/(R*R))/(M/R)==1/R
            U,V=gains(z,M)
            close(U+V,dec(M*M/R))

def test_gap():
    # A hidden interval surrounding the middle vertex of a four-item curve.
    a=(F(31,100),F(27,100),F(23,100),F(19,100))
    b=(F(1,4),)*4
    c=(a[0],a[1]+F(1,1000),a[2]-F(1,1000),a[3])
    for z in (F(-7,4),F(-3,2),F(3,2),F(7,4)):
        assert winners(z,a,b)==winners(z,c,b)
        assert kernel(z,a,b)==kernel(z,c,b)
    assert winners(F(0),a,b)!=winners(F(0),c,b)


def W(x):
    def numerator(d):
        return (1-x)*2*d*(1+d)-(1-x*d*d)**2-d*d*(1-x)*(1-x*d*d)
    def value(d):
        return (1+d*d*(1-x)/(1-d*d*x))/(1+d)
    lo,hi=F(0),F(1)
    for _ in range(108):
        mid=(hi+lo)/2
        if numerator(mid)<0:
            lo=mid
        else:
            hi=mid
    lower=(1+lo*lo*(1-x)/(1-lo*lo*x))/(1+hi)
    return dec(lo),dec(hi),dec(lower),dec(value(hi))

def tradeoff():
    for r in [F(0),F(1,100),F(1,10),F(1,2)]:
        left,right,low,high=W(r*r)
        assert right-left<D('1e-31') and high-low<D('1e-31')
        print(f"Improvement {float(r):.2%} gives guaranteed welfare {100*low:.6f}% at distance {left:.6f}.")
        if r==F(1,10):
            assert D('0.82741684')<low<high<D('0.82741685')
        for d in [F(1,7),F(1,3),F(1,2),F(4,5)]:
            hard=d*d*(1-r*r)/(1-r*r*d*d)
            easy=d*d*(1+r)/(1+(2*d-1)*r)
            assert hard<=d*d<=easy<=d
            for eps in [F(1,100),F(1,100000),F(1,10**16)]:
                a=(d+eps,1-d-2*eps,eps)
                b=a[::-1]
                L=kernel(-2*r,a,b)[0]
                H=kernel(2*r,a,b)[0]
                x=tuple((v+w)/2 for v,w in zip(L,H))
                gain=dot(a,x)-dot(b,x)
                assert dec(hard)-tol<=gain<=dec(easy)+tol
                assert abs(gain-dec(easy))<=20*dec(eps)
                close(dot(a,x)-half,gain/2)
    for d in [F(j,29) for j in range(1,10)]:
        r=d/(1-2*d)
        f=lambda q:(1+q)/(1+(2*d-1)*q)
        slope=(1-d)/(r*(1+(2*d-1)*r)**2)
        assert f(1)-f(r)==slope*(1-r*r)
        for j in range(100):
            z=F(j,100)
            assert f(z)<=f(r)+slope*(z*z-r*r)

if __name__=='__main__':
    tradeoff()
    det_test()
    test_feasibility()
    test_chart()
    test_gap()
    print("Confirmed the negative determinant, ratio cuts, truthfulness, refinements and the missing-support example.")

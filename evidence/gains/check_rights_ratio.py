"""Unequal initial chances. No external dependencies, Python 3.11+.
Decimal arithmetic for the tables. The 10% example uses rational bounds.
"""
from decimal import Decimal as R, getcontext
from fractions import Fraction as Q
from itertools import product

getcontext().prec=70
one=R(1)
eps=R('1e-39')

def integral(z):
    return (-(1-z).ln()-z)/(z*z) if z else one/2

def capacity(z):
    return (1-z)*integral(z)

def mean(z):
    if not z: return R(2)/3
    mass=1/(1-z)-integral(z)
    return (mass-integral(z))/(z*mass)

def root(low,high,fn):
    for _ in range(150):
        mid=(low+high)/2
        if fn(mid)>0: high=mid
        else: low=mid
    return (low+high)/2

def ratio(p,z,y):
    return (1+p*y*y/integral(z)/(1-z*y))/(1+y)

def optimum(p):
    zmax=R(0) if p==one/2 else root(R(0),one,lambda z:p-capacity(z))
    if p>=R(9)/32: z=R(0)
    else:
        def fn(z):
            t=mean(z)
            return p*t*(2+(1-z)*t)-integral(z)*(1-z*t)**2
        assert fn(R(0))<0<fn(zmax)
        z=root(R(0),zmax,fn)
    d=root(R(0),one,lambda y:p*y*(2+(1-z)*y)-integral(z)*(1-z*y)**2)
    result=ratio(p,z,d)
    assert capacity(z)>=p-eps
    if z: assert abs(d-mean(z))<eps
    for j in range(101):
        t=R(j)/100
        assert ratio(p,z,t)>=result-eps
        assert ratio(p,zmax*t,d)<=result+eps
    return z,d,result

def types(m,n):
    def divide(m,n):
        if m==1: yield (n,);return
        for i in range(n+1):
            for t in divide(m-1,n-i):yield (i,)+t
    return [tuple(R(v)/n for v in counts) for counts in divide(m,n)]

def dot(a,x):
    return sum(i*j for i,j in zip(a,x,strict=True))

def offer(p,z,a,b):
    m=len(a)
    def quality(t,s):
        if not z:return t-s
        return (1-z+z*t)/(1-z+z*s)
    # Optimize over every subset, independently check the sorted prefixes.
    score,t,s,S=max((quality(dot(a,w),dot(b,w)),dot(a,w),dot(b,w),w)
                    for w in product((0,1),repeat=m))
    order=sorted(range(m),key=lambda i:a[i]/b[i] if b[i] else R('Infinity'),reverse=True)
    scores=[quality(sum((a[i] for i in order[:j]),R(0)),
                    sum((b[i] for i in order[:j]),R(0))) for j in range(m+1)]
    assert abs(max(scores)-score)<eps
    if z:
        A,B=1-z+z*t,1-z+z*s
        mass=p*(t-s)/(integral(z)*A*B)
        moment=p/(z*z*integral(z))*((A/B).ln()+(1-z)*(1/A-1/B))
    else:
        mass=2*p*(t-s)
        moment=p*(t*t-s*s)
    x=tuple(p-moment+mass*i for i in S)
    assert min(x)>=-eps and max(x)<=1+eps
    return x

def test(p,z,m,n):
    T=types(m,n)
    menu={(a,b):offer(p,z,a,b) for a,b in product(T,repeat=2)}
    for (a,b),x in menu.items():
        U,V=dot(a,x)-p,p-dot(b,x)
        d=sum(abs(i-j) for i,j in zip(a,b))/2
        assert min(U,V)>=-eps
        assert U+eps>=V
        assert abs(U-V)<eps if not z else (U>V if d else abs(U-V)<eps)
        lower=p*d*d/integral(z)/(1-z*d)
        assert U+V>=lower-eps
        for c in T:
            assert dot(a,menu[c,b])<=dot(a,x)+eps
            assert dot(b,menu[a,c])>=dot(b,x)-eps
        if a[0]==1 and b[0]==1-d:
            assert abs(U+V-lower)<eps

def ten_percent():
    p,z,R0=Q(1,10),Q(3,4),Q(63,100)
    # log(4) = 4 atanh(1/3). Bound the tail of the positive series.
    lo=4*sum(Q(1,(2*j+1)*3**(2*j+1)) for j in range(6))
    hi=lo+Q(4,13*3**13)*Q(9,8)
    assert Q(11,8)<lo<hi<Q(139,100)
    assert (lo-z)/z**2*(1-z)>p
    assert (hi-z)/z**2<Q(8,7)
    # Lower bound (1 - R0*(1+d))*(1-z*d) + p*d^2/I(z).
    c,b,a=1-R0,-R0-z*(1-R0),R0*z+p*Q(7,8)
    assert a>0 and b*b<4*a*c
    p0=Q(9,32); d0=Q(2,3)
    assert 2*p0*d0*(2+d0)==1
    assert (1+2*p0*d0*d0)/(1+d0)==Q(3,4)
    print("Rational checks at 10% and 9/32 pass.")

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Checks require assertions")
    ten_percent()
    print('p, ratio with equal gains, best ratio, optimal z, hardest distance')
    for s in ['.5','.30','.28125','.28','.25','.2','.15','.1','.05','.01','.001']:
        p=R(s)
        z,d,result=optimum(p)
        t=min((1+one/(2*p)).sqrt()-1,one)
        equal=ratio(p,R(0),t)
        print(s,*(f'{x:.10f}' for x in (equal,result,z,d)))
        if p<R(9)/32: assert result>equal
        else: assert abs(result-equal)<eps
        if s in ['.5','.28125','.25','.1','.01']:
            for m,n in [(2,9),(3,4),(4,3)]:test(p,z,m,n)
    print("Feasibility, participation, incentives, distance bounds and saddle comparisons pass.")

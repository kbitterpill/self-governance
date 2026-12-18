"""Rational checks for What one fixed pair is worth after every subdivision.
Checks cover the finite dual certificate, example angular identities with
rational trigonometric data and a literal product of two experiments.
They do not check the limiting or representation arguments.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import prod


def below(v,x,y):
    """Prove P_v(x)>=y by a comparison without floating-point roots."""
    assert 0<v<1 and 0<x<1 and 0<=y<=1
    if x+v>=1:return True
    gap=y-((1-v)*x+v*(1-x))
    return gap<=0 or gap**2<=4*v*(1-v)*x*(1-x)


def certificate():
    a=[F(1,2),F('.403'),F('.097')]
    b=[F('.103'),F('.397'),F(1,2)]
    c=[F('.50496'),F('.39504'),F('.1')]
    e=[F('.04175'),F('.34821'),F('.61004')]
    assert all(sum(v)==1 for v in (a,b,c,e))
    assert all(a[i]*b[i+1]>a[i+1]*b[i]for i in range(2))
    for j in (1,2):
        assert below(F(1,5),sum(b[:j]),sum(c[:j]))
        assert below(F(3,10),sum(a[-j:]),sum(e[-j:]))
    assert sum(b[:2])==sum(a[-2:])==F(1,2)
    fees=[max(0,81*x-78*y,16*p-13*q) for x,y,p,q in zip(a,c,b,e)]
    assert [100000*f for f in fees]==[111312,182988,6948]
    ratio=(78*F('.6')+13*F('.65')+sum(fees))/(81*sum(a[:2])+16*sum(b[-2:]))
    assert ratio==F(1456562,2187375)<F(333,500)<F(2,3)
    print("Individual ceiling",ratio,float(ratio))


def triangle(r):
    """Return a rational sine and cosine from the tangent of a half angle."""
    return (2*r/(1+r*r),(1-r*r)/(1+r*r))


def angles():
    for i,j in product(range(1,50),repeat=2):
        s,c=triangle(F(i,50))
        u,v=triangle(F(j,50))
        if c*v<=s*u:continue
        q=s*s
        g=u*u
        y=(s*v+c*u)**2
        t=(c*v-s*u)**2
        assert 0<q<y<1 and 0<t<1-g and q<1-g
        assert t==1-y
        def correction(s,c):return F(1,2)-s*s-s*c*u/v
        assert correction(s,c)+correction(c*v-s*u,s*v+c*u)==0
        derivative=1-2*q+(1-2*g)*s*c/(u*v)
        assert g*derivative-y+F(1,2)==correction(s,c)
        r=(c*(c*v-s*u))/(s*(s*v+c*u))
        z=r*(y-q)**2/((1+(r-1)*y)*(1+(r-1)*q))
        assert z==g
        for p in [F(1,4),F(1,2),F(1),F(4),F(19,3)]:
            assert p*(y-q)**2/((1+(p-1)*y)*(1+(p-1)*q))<=g
    print('Angle, complementary cuts and attaining ratios verified.')


def tensor():
    tests=[((F(3,4),F(1,4)),(F(1,3),F(2,3))),
           ((F(2,5),F(3,5)),(F(3,5),F(2,5)))]
    n=4
    v=[2,1]
    words=list(product([0,1],repeat=n*len(tests)))
    def density(w,state):
        return prod(tests[p][int(t>=state[p])][w[n*p+t]]
                    for t in range(n)for p in range(len(tests)))
    base=[density(w,v)for w in words]
    assert sum(base)==1
    for p,(a,b)in enumerate(tests):
        adj=v.copy();adj[p]+=1
        altered=[density(w,adj)for w in words]
        assert sum(altered)==1
        for i in range(2):
            subset=[k for k,w in enumerate(words)if w[n*p+v[p]]==i]
            assert sum(base[k]for k in subset)==b[i]
            assert sum(altered[k]for k in subset)==a[i]
            assert all(a[i]*base[k]==b[i]*altered[k]for k in subset)
    classes=defaultdict(list)
    for k,w in enumerate(words):
        signature=tuple((sum(w[p*n:p*n+b]),sum(w[p*n+b:(p+1)*n]))
                        for p,b in enumerate(v))
        classes[signature].append(k)
    for counts,fiber in classes.items():
        assert len({base[k]for k in fiber})==1
        for p in range(2):
            assert F(sum(words[k][n*p+v[p]]for k in fiber),len(fiber))==F(counts[p][1],n-v[p])
            assert F(sum(words[k][n*p+v[p]-1]for k in fiber),len(fiber))==F(counts[p][0],v[p])
    print('Exact proportional fibers and conditional frequencies verified.')


if __name__=='__main__':
    if not __debug__:raise SystemExit("Enable assertions.")
    certificate()
    angles()
    tensor()

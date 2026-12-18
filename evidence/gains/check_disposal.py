"""A compressed finite certificate for truthful division with free disposal.

Python 3.10+ standard library only. The large rational construction uses
level counts symbolically. A separate small example materializes every item
and verifies each involution. No optimization, calculus or floats are used
in any test of an inequality.
"""
from fractions import Fraction as Q
from itertools import product,accumulate
from math import lcm,prod

def check_all_cuts(t,h,f,w,error):
    # test the exact cumulative response at both endpoints of each interval
    v=t+h
    mass=list(accumulate(w,initial=Q(0)))
    F=list(accumulate([a*b for a,b in zip(w,f)],initial=Q(0)))
    S=[x-t*y for x,y in zip(mass,F)]
    T=[x+t*y for x,y in zip(mass,F)]
    S1=[x-v*y for x,y in zip(mass,F)]
    T1=[x+v*y for x,y in zip(mass,F)]
    slope=(2-error)*h/t
    eta=1+slope
    C=[]
    m=len(f)//2
    for j in range(2*m+1):
        if j in (0,2*m):
            new=T[j]
        else:
            assert S1[j]<=S[j]<=S1[j+1]
            new=T1[j]+(S[j]-S1[j])*(1+v*f[j])/(1-v*f[j])
            assert new==T[j]+2*h*F[j]/(1-v*f[j])
        C.append(new-Q(1,2)-eta*(T[j]-Q(1,2)))
    assert all(C[j]>=0 for j in range(m+1))
    assert all(C[j]>=C[j+1] for j in range(m,2*m))
    assert all(C[j]+C[2*m-j]>=0 for j in range(m+1))
    # Half the sum of two nested cutoffs describes each layer.
    assert all(C[j]+C[k]>=0 for j in range(m+1) for k in range(j,2*m-j+1))

def main_case():
    d=Q(29,70)
    error=Q(2,125)
    f=[Q(4999,5000)]
    while f[-1]>error:
        f.append((f[-1]-error)/(1+2*d*f[-1]))
    assert 2*f[-1]/(1+f[-1])<=error
    m=len(f)
    n=1000
    w=[Q(67,100*n)]*(m-1)
    w=[Q(1,2)-sum(w)]+w
    f=f+[-x for x in f[::-1]]
    w=w+w[::-1]
    lam=sum(a*abs(b) for a,b in zip(w,f))
    side=10**9
    t0=d/((1-Q(1,side))*lam)
    h=(1-t0)/n
    assert d<t0<1
    assert min(w)*(1-f[1])>=h/2
    for j in range(m-1):
        assert f[j]-f[j+1]==2*d*f[j]*f[j+1]+error
    # Check every adjacent-test cutoff inequality as a redundant check.
    # Round the running product down at each step.
    scale=10**25
    lower=scale
    for i in range(n):
        t=t0+i*h
        check_all_cuts(t,h,f,w,error)
        lower=int(lower*(1+(2-error)*h/t))
    G=lam*scale/lower+Q(12*n,side)
    ratio=(1+G)/(1+d)
    assert ratio<Q(5,6)
    print("Positive levels on one side",m)
    print("Discounted comparison product at least",lower,"/",scale)
    print("Total ratio ceiling at most",(ratio*10**10).__ceil__(),"/",10**10)
    print("Strict separation from 5/6 verified.")

def literal_example():
    # One bin in each half. Two test parameters yield two independent axes.
    f=[Q(1),Q(-1)]
    w=[Q(1,2)]*2
    ts=[Q(1,3),Q(1,2)]
    D=3
    labels=list(product(range(D),repeat=2))
    scales=[(1+t)/(1-t) for t in ts]
    v={j:prod(s**e for s,e in zip(scales,j)) for j in labels}
    binweights=[[a*(1-t*g) for a,g in zip(w,f)] for t in ts]
    C=lcm(*((b/x).denominator for row in binweights for b in row for x in v.values()))
    counts={j:int(C/v[j]) for j in labels}
    offsets={}
    raw=[]
    for j in labels:
        offsets[j]=len(raw)
        raw.extend([v[j]/(C*len(labels))]*counts[j])
    assert sum(raw)==1 and min(raw)>0
    for a,t in enumerate(ts):
        perm=list(range(len(raw)))
        for j in labels:
            if j[a]==D-1:
                continue
            nxt=tuple(k+(r==a) for r,k in enumerate(j))
            size=counts[j]*binweights[a][0]
            assert size==counts[nxt]*binweights[a][1] and size.denominator==1
            for k in range(int(size)):
                left=offsets[j]+k
                right=offsets[nxt]+counts[nxt]-int(size)+k
                assert perm[left]==left and perm[right]==right
                perm[left],perm[right]=right,left
        assert all(perm[perm[i]]==i for i in range(len(raw)))
        other=[raw[i] for i in perm]
        assert sum(abs(b-x) for b,x in zip(raw,other))/2==t*(1-Q(1,D))
    print("Exact involutions and the one common opponent verified on",len(raw),"items.")

if __name__=="__main__":
    literal_example()
    main_case()

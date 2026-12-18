"""Finite-market extrema by rational certification of every cutoff.
Floating-point bisection merely suggests brackets. No float enters a check.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import factorial, log
S=1<<58
def series(x):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    a=2*sum(z**(2*i+1)/(2*i+1) for i in range(23))
    b=a+2*z**47/(47*(1-z*z))
    m=1<<84
    return Q(int(a*m),m),Q(int(b*m)+1,m)
L,H=series(Q(2))
def gap(r,k):
    y=1/r
    j=0
    while y>2:
        j+=1
        y/=2
    a,b=series(y)
    c,d=1-r*(b+j*H),1-r*(a+j*L)
    assert 0<c<d<1
    return c**k+k*r-1,d**k+k*r-1
def fixed(k):
    l=0
    u=1/k
    for j in range(52):
        t=(l+u)/2
        if (1+t*log(t))**k+k*t-1>0:u=t
        else:l=t
    m=1<<46
    a,b=Q(int(l*m)-1,m),Q(int(u*m)+2,m)
    assert 0<a<b<1 and gap(a,k)[1]<0<gap(b,k)[0]
    return a,b
e=sum(Q(1,factorial(i)) for i in range(30))
E=e+Q(2,factorial(30))
assert 1-(1-1/E)**101>Q(99,100)
rows={}
for line in Path("trace.big").read_text().splitlines()[:100]:
    k,l,h=map(int,line.split())
    if k==1:
        rows[k]=[(0,0)]*3+[(1,1)]*2
        continue
    a,b=Q(S,k*S+h),Q(S,k*S+l)
    u,v=fixed(k)
    p,q=1-(1-1/E)**k,1-(1-1/e)**k
    f,g=a-v,b-u
    assert 0<f<g
    rows[k]=[(k*f,k*g),(f,g),(k*f/q,k*g/p),(k*u/q,k*v/p),(k*a/q,k*b/p)]
    if k==10:print("unemployment at ten",float(1-k*u),float(1-k*a))
tails=[Q(2,101),Q(2,101**2),Q(2,101)/Q(99,100),Q(99,101),Q(99,101)]
assert len(rows)==100
for j,i in enumerate([10,5,9,7,6]):
    l,u=rows[i][j]
    if j>=3:assert u<min([tails[j]]+[rows[k][j][0] for k in rows if k!=i])
    else:assert l>max([tails[j]]+[rows[k][j][1] for k in rows if k!=i])
    print(["success gain","private gain","efficiency gain",
           "fixed efficiency minimum","adaptive efficiency minimum"][j],
           i,"[",int(l*10**11),",",int(u*10**11)+1,"] / 10^11")

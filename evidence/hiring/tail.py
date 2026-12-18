"""Independent integer tail enclosure for the adaptive constant, no packages.
Feed the trace from bounds.cpp on standard input. Optional number of rows.
All floating-point operations are display only.
"""
from fractions import Fraction as Q
from math import factorial,isqrt,prod
from sys import stdin,argv
S=1<<58
cut=int(argv[1]) if len(argv)>1 else 1<<30
def ceil(x,y):
    return -((-x)//y)
def posfrac(l,h,y,z):
    return S*l//z,ceil(S*h,y)
def times(u,v):
    a,b=u;c,d=v
    p=a*c,a*d,b*c,b*d
    return min(p)//S,ceil(max(p),S)
def plus(u,v):
    return u[0]+v[0],u[1]+v[1]
def minus(u,v):
    return u[0]-v[1],u[1]-v[0]
def poisson(j,l,h):
    # Poisson probability masses relative to mass at j, rounded outward.
    # Directions from j have decreasing successive ratios.
    x=j*S+l
    y=j*S+h
    L=H=S
    a=b=S
    for k in range(j,0,-1):
        r=k*S
        a=(a*r)//y
        b=ceil(b*r,x)
        L+=a;H+=b
        if b<=4096 and r<x: # tail from present weight at most b*r/(x-r)
            H+=ceil(b*r,x-r)
            break
    A=B=0
    a=b=S
    k=j
    while True:
        k+=1
        r=k*S
        a=(a*x)//r
        b=ceil(b*y,r)
        A+=a;B+=b
        if r>y and b<=4096:
            B+=ceil(b*y,r-y)
            break
    pj=posfrac(S,S,L+A,H+B)
    fj=(S*L//(L+B),ceil(S*H,H+A))
    return pj,fj

e0=sum(Q(1,factorial(i)) for i in range(30))
e1=e0+Q(2,factorial(30))
assert int((e0-1)*S)==int((e1-1)*S)==495261017751401641
assert 18*S<2**72
assert prod(Q(1,k+1)+Q(1,4) for k in range(46))*S<1
a0=(0,0)
q0=(S,S)
U=(S,S)
n=0
for line in stdin:
    if n>=cut:break
    j,l,h=map(int,line.split())
    assert j==n+1 and 0<l<=h<2*S
    if j==1:assert l==int((e0-1)*S) and h==l+1
    n=j
    q=(S*l//(j*S+l),ceil(S*h,j*S+h))
    A=(j*q[0],j*q[1])
    p,F=poisson(j,l,h)
    U=minus(U,plus(times(minus(a0,A),minus(F,(S//2,S//2))),times(q0,p)))
    q0,a0=q,A
    if j<6 or (j&(j-1))==0:
        print(f"{n:5d}  a={l/S:.11f} to {h/S:.11f}, "
              f"r={S/(j*S+h):.10f}, U=[{U[0]/S:.11f}, {U[1]/S:.11f}]",flush=True)
assert h<=S and n>=5
# Machin's identity, alternating series for arctan.
def arctan(d):
    def approx(N):
        return sum(Q((-1)**i,d**(2*i+1)*(2*i+1)) for i in range(N))
    return approx(26),approx(27)
a,b=arctan(5)
c,d=arctan(239)
pi0=16*a-4*d
pi1=16*b-4*c
def invroot(x):
    return Q(isqrt(S*S*x.denominator//x.numerator),S)
lam=invroot(2*pi0*(n+1))+Q(1,S)
ap=Q(h,S)
ep=ap**2/(n+ap)
gp=2*(1+Q(1,n))*(invroot(2*pi0*n)+Q(1,S))
gm=2*invroot(2*pi1*(n+1))*(1-(Q(1,12)+ap**2/2)/(n+1))
lo=(Q(U[0],S)-lam*(ap+ep)-gp*ap)/(Q(1,2)-lam)
hi=(Q(U[1],S)+lam*(ap+ep))/(Q(1,2)+lam+gm)
assert 0<lo<=hi<1
def show(a,b,k=10):
    z=10**k
    l=z*a.numerator//a.denominator
    h=ceil(z*b.numerator,b.denominator)
    return f"[{l//z}.{l%z:0{k}d}, {h//z}.{h%z:0{k}d}]"
print("C",show(lo,hi))
print("proportional reduction",show(1-hi,1-lo))

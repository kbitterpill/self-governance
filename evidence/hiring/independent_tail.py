"""Check the Poisson tail independently with 104-bit directed integers.
Read the three certified cutoff columns on standard input.
"""
from sys import stdin
from math import isqrt, factorial
from fractions import Fraction as Q
S = 1<<104
B = 1<<58
def up(a,b): return -((-a)//b)
def add(a,b): return a[0]+b[0],a[1]+b[1]
def neg(a): return -a[1],-a[0]
def mul(a,b):
    x,y=a; z,w=b
    vals=(x*z,x*w,y*z,y*w)
    return min(vals)//S,up(max(vals),S)
def powi(a,n):
    z=(S,S)
    while n:
        if n&1:z=mul(z,a)
        n>>=1
        if n:a=mul(a,a)
    return z
def frac(a,b):return a*S//b,up(a*S,b)
def expo(a):
    assert 0 <= a <= 2*B
    lo=hi=S
    for i in range(48,0,-1):
        lo,hi=S-up(a*hi,i*B), S-(a*lo)//(i*B)
    return lo-1,hi+1
assert 2**49*S < factorial(49)
def poi(j,t,pj):
    # p_j(j+t/B) from p_j(j). Horner evaluates the left sum
    # of falling-factorial ratios. Terms after 12 sqrt(j)
    # are each <= exp(-72) < 2^-72.
    z=j*B+t
    p=mul(pj,mul(expo(t),powi(frac(z,j*B),j)))
    m=min(j,12*(isqrt(j)+1))
    L=H=S
    for l in range(m-1,-1,-1):
        r=(j-l)*B
        L,H=S+L*r//z,S+up(H*r,z)
    if m<j:H+=up(j*S,1<<72)
    return p,mul(p,(L,H))
A0=(0,0)
q0=U=(S,S)
pcenter=exp1=expo(B)
n=0
for row in stdin:
    j,l,h=map(int,row.split())
    assert j==n+1 and 0<l<=h<2*B
    n=j
    if j>1:pcenter=mul(pcenter,mul(exp1,powi(frac(j,j-1),j-1)))
    ph,fh=poi(j,l,pcenter)
    pl,fl=poi(j,h,pcenter)
    p,F=(pl[0],ph[1]),(fl[0],fh[1])
    assert 0<p[0]<=p[1]<F[0]<=F[1]<S
    q=(S*l//(j*B+l),up(S*h,j*B+h))
    A=j*q[0],j*q[1]
    U=add(U,add(mul(add(A,neg(A0)),add(F,(-S//2,-S//2))),neg(mul(q0,p))))
    A0,q0=A,q
    if j in (3,64,1024,16384):
        print(f"n={j}, U in [{U[0]/S:.13f}, {U[1]/S:.13f}]",flush=True)
assert n>=5 and h<B
def atan(x):
    z=sum(Q((-1)**j,(2*j+1)*x**(2*j+1)) for j in range(20))
    return z,z+Q(1,41*x**41)
u,v=atan(5);w,z=atan(239)
pilo,pihi=16*u-4*z,16*v-4*w
def invsqrt(x):
    t=isqrt((S*S*x.denominator)//x.numerator)
    return Q(t,S),Q(t+1,S)
a=Q(h,B)
d=a*a/(n+a)
lam=invsqrt(2*pilo*(n+1))[1]
gm=2*invsqrt(2*pihi*(n+1))[0]*(1-(Q(1,12)+a*a/2)/(n+1))
gp=2*(1+Q(1,n))*invsqrt(2*pilo*n)[1]
lo=(Q(U[0],S)-lam*(a+d)-gp*a)/(Q(1,2)-lam)
hi=(Q(U[1],S)+lam*(a+d))/(Q(1,2)+lam+gm)
print('C, outward, 12 places:',lo.numerator*10**12//lo.denominator,up(hi.numerator*10**12,hi.denominator))
if n==16384:
    assert Q('.3126832553')<=lo<=hi<=Q('.3128364822')
    print('Candidate bounds enclose the independent intervals.')

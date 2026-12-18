"""Exact arithmetic for the two-slot, two-threshold prophet-secretary bound.

Python 3 standard library. This checks only the finite arithmetic in the
written proof. All strict decimal bounds are rational.
"""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

def add(a, b):
    m=max(len(a),len(b))
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(m)]

def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

def scale(a,t):
    return [t*x for x in a]

one=[Q(1)]
zero=[Q(0)]
def integrate(f,x,y):
    return sum(v*(y**(i+1)-x**(i+1))/(i+1) for i,v in enumerate(f))

def split(n,m,p):
    # n other active labels, m uniformly timed, remaining late.
    # p = number of factors g in w.
    val=Q(0)
    for lo,hi,G in [(Q(0),T,zero),(T,Q(1),[-T/(1-T),1/(1-T)])]:
        U=[Q(0),Q(1)]
        C=[one,zero]
        for F in [U]*m+[G]*(n-m):
            D=add(one,scale(F,-1))
            C=[mul(C[0],D),add(mul(C[1],D),mul(C[0],F))]
        H=add(C[1],scale(C[0],-1))
        for F in [G]*p+[U]*(2-p):
            H=mul(H,F)
        val+=integrate(H,lo,hi)
    return val

T=Q(3,7)
A=Q(3,2)
table={(0,0):["-1/3","-34/147","-4/21"], (1,1):["1/6","158/1029","20/147"],
       (2,0):["1/105","31/735","4/105"], (2,1):["4337/72030","274/5145","31/735"],
       (2,2):["1/15","1696/36015","184/5145"]}
for nm,row in table.items():
    assert all(split(*nm,i)==Q(c) for i,c in enumerate(row))
for i in range(3):
    J=-split(0,0,i)
    assert J>=Q(4,21)
    assert split(1,0,i)<=split(1,1,i)<=Q(1,6)
    assert max(split(2,m,i) for m in range(3))<=min(Q(1,15),J/3)
    assert Q(1,20)<=min(Q(1,15),J/3)
assert Q(1,6)+Q(1,15)==Q(7,30)
def expm(x,n):
    return sum((-x)**i/factorial(i) for i in range(n+1))

def B_lo(z):
    return 2-(2+z)*expm(z,28)

def L_lo(z):
    C=(1-T)/(z-A*T)
    assert 1/A>C
    return (1/A-C)*B_lo(A*T)+(C+Q(7,30))*B_lo(z)-Q(7,30)*A

a=Q("1.7")
b=Q("2.11")
assert (b-T*A)/(1-T)<Q("2.57")
assert B_lo(b)>Q("1.501")
assert (A-1+(2-A)/(2+a))/3+(a-A)/6 < Q(".246")
assert (1-T)*expm(Q(2),28)/3<Q(7,30)*b*expm(b,29)
assert L_lo(a)>Q(".7516") and L_lo(b)>Q(".7544")
assert 1-2*expm(Q(2),29)<Q(".72933")
print("Each integrated split coefficient and the two endpoint margins are certified.")


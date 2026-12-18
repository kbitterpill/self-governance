"""Scalar inequalities in the Graver complexity paper. All checks exact."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as choose
from math import prod,comb

if not __debug__:raise RuntimeError('Run without -O')

Z = [Q(b) for b in ['0','1/4','1/2','3/5','3/4','1','9/8','3/2','3']]
U = [Q(b,1000) for b in [-1760,-1010,-626,-476,-251,-1,93,374,759]]
V = [Q(b,1000) for b in [-1883,-1052,-596,-433,-283,-1,95,294,294]]

# Generate every ordered rooted tree with j edges by its successive subtrees.
def trees(j):
    if j==0:
        yield ()
    else:
        for a in range(j):
            for first in trees(a):
                for rest in trees(j-1-a):
                    yield (first,)+rest

def counts(t):
    yield len(t)
    for b in t:
        yield from counts(b)

def weights(j):
    result=[Q(0) for _ in range(j+1)]
    for t in trees(j):
        h,*c=counts(t)
        w=Q(3**h*2**(j-h),9**j)
        result[0]+=w
        # The root has factor x independently of its number of children.
        for k in [0]+c:
            result[1+k]+=w
    return result

assert weights(1)==[Q(1,3),Q(2,3)]
assert weights(3)==[Q(a,243) for a in (29,92,20,4)]
print('ordered tree weights verified')

def interpolate(x,v):
    for i,(a,b) in enumerate(zip(Z,Z[1:])):
        if a<=x<=b:return ((b-x)*v[i]+(x-a)*v[i+1])/(b-a)
    raise ValueError(x)

for arr,k in [(U,2),(V,4)]:
    gap=min(prod(Z[j] for j in I)-1-sum(arr[j] for j in I)
            for I in choose(range(len(Z)),k))
    assert gap==Q(1,1000)
    print('product',k,'knot margin',gap)

def logs(x):
    if x<1:
        a,b=logs(1/x)
        return -b,-a
    t=(x-1)/(x+1)
    assert Q(0)<=t<1
    s=2*sum(t**k/k for k in range(1,62,2))
    return s,s+2*t**63/(63*(1-t*t))

coeff=[1,-5,10,0,-15,-15,30]
# h(s)=6-(5+15*s**4)*(1-s)*(1+2*s)
for s in range(7):
    assert sum(a*s**k for k,a in enumerate(coeff))==6-(5+15*s**4)*(1-s)*(1+2*s)
def h(x):return sum(a*x**k for k,a in enumerate(coeff))
assert [sum(coeff[j]*comb(6-j,i-j) for j in range(i+1)) for i in range(7)]==[1,1,0,10,10,-24,6]
a,b=Q(7702,10000),Q(7703,10000)
assert h(Q(0))>0 and h(a)<0 and h(b)>0
gap=logs(1/((1-a)**2*(1+2*a)))[0]-Q(5,2)*(b*b+b**6)
assert gap>Q(3,1000)
print('spectral inequality interior margin above',gap*1000//1,'thousandths')

def value(d):
    x=Q(3,d);y=(3-x)/2
    u=interpolate(x,U)
    v0,v1,v2=[interpolate(x*y**h,V) for h in range(3)]
    return 3*(x*logs(x)[0]-x+1)+Q(5,2)*(Q(110,243)+Q(2,3)*u
              +(92*v0+20*v1+4*v2)/243)-Q(62,25)*(x-1)
gaps=[value(d)-Q(28,25) for d in range(1,30)]
assert min(gaps)>Q(8,1000)
print('degree 1 to 29 margin above',min(gaps)*1000//1,'thousandths')

u1=(U[1]-U[0])/Z[1];v1=(V[1]-V[0])/Z[1]
assert Q(1,10)*Q(3,2)**2<Z[1] and v1>=0
a0=3+Q(5,2)*(Q(110,243)+Q(2,3)*U[0]+Q(116,243)*V[0])+Q(62,25)
a1=-3+Q(5,2)*(Q(2,3)*u1+(92+20*Q(29,20)+4*Q(29,20)**2)*v1/243)-Q(62,25)
assert a0>Q(1431,1000) and a1>Q(394,100)
assert logs(Q(10))[1]<Q(231,100)
assert a1+3*(1-Q(231,100))>0 and a0-Q(3,10)>Q(28,25)
assert logs(Q(3))[1]<Q(11,10)
assert logs(Q(2))[1]<Q(7,10)
assert logs(Q(12))[1]<3
assert Q(3,2)*logs(Q(3))[1]-Q(14,25)<logs(Q(2969,1000))[0]
assert 3+36*Q(7,10)+Q(5,2)<Q(4096,100)
print('large degrees and strict exponential gap verified')

"""Independent permutation check of the two-cutoff calculator."""
import itertools
from math import factorial,comb
from fractions import Fraction as F
from switch import prepare,example,calibrate,evaluate,benchmark,qualify

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

A=prepare(example("unequal"),2)
n=len(A)
a,t,lo,hi,m,M=calibrate(A,2,F(3,4))
V,D,cuts=evaluate(A,2,a,t,lo)
assert m<=a<=M and hi-lo<F(1,10**12)
assert qualify(A,a)[0:2]==(1,F(14,425))
H=benchmark(A,2)
offline=F(0)
for outcome in itertools.product(*[list(law.items()) for law in A]):
    pr=F(1)
    for v,x in outcome:pr*=x
    offline+=pr*sum(sorted([v for v,_ in outcome])[-2:])
assert H==offline==F('7.179')

averaged=F(0)
def solution(order,j):
    v1=v2=F(0)
    for place,i in reversed(list(enumerate(order))):
        bar,r=cuts[int(place>=j)]
        x1=x2=F(0)
        for u,p in A[i].items():
            chance=F(u>bar)+F(u==bar)*r
            x1+=p*(chance*u+(1-chance)*v1)
            x2+=p*(chance*(u+v1)+(1-chance)*v2)
        v1,v2=x1,x2
    return v2
for j in range(n+1):
    tot=sum(solution(perm,j) for perm in itertools.permutations(range(n)))
    averaged+=F(comb(n,j),factorial(n))*t**j*(1-t)**(n-j)*tot
assert averaged==V and V/H>F('.86215') and D>F('.78510')
print("Independent enumeration agrees on the five unequal laws.")

A=prepare(example("forty"),2)
a,t,lo,hi,m,M=calibrate(A,2,F(3,4))
V,D,cuts=evaluate(A,2,a,t,lo)
assert m<=a<=M and hi-lo<F(2,10**12)
assert F('.76406')<V/benchmark(A,2)<F('.76407')
print("The common calibration yields 76.41 percent in the forty-offer example.")

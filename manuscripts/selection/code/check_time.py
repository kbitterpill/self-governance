"""Cross-check the analytic timing identity using exact finite distributions."""
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Requires Python assertions")


def mass(n,k,j):
    return F(comb(2*k,j)*comb(2*(n-k),n-j),comb(2*n,n))


def audit(n,k):
    m=F(k,n)
    r=n-k
    p0=mass(n,k,k)
    u=sum(mass(n,k,j)*(j-k) for j in range(k+1,min(n,2*k)+1))
    assert u==m*r*p0/2
    # Method 1. Conditional on S first-half successes, kth time is uniform order statistic.
    D=sum(mass(n,k,j)*(n-F(k*(n+1),j+1)) for j in range(k,min(2*k,n)+1))
    # Method 2. Count kth marked position directly in the whole permutation.
    at=lambda t: F(comb(t-1,k-1)*comb(2*n-t,k),comb(2*n,2*k))
    assert D==sum((n-t)*at(t) for t in range(k,n))
    assert sum(at(t)*(n-t) for t in range(k,n+r+1))==F(r,2*k+1)
    assert m*D==u+m*F(r,4*k+2)
    assert D>u/m
    for i in range(1,r+1):
        assert (n-i)*at(n-i)==(n+i)*at(n+i)
    # Independent comparison with the expression that omits the residual term.
    omitted=sum(mass(n,k,j)*F(n-j,j+1) for j in range(k,min(2*k,n)+1))
    wrong=sum(mass(n,k,j)*F((n+1)*(j-k),j+1) for j in range(k,min(2*k,n)+1))
    assert D==wrong+omitted and omitted>0


for k,r in [(1,1),(1,3),(3,6),(39,11),(156,44),(400,100),(500,1)]:
    audit(k+r,k)
for k in range(11,60):
    for r in range(3,11*k//39+1):
        audit(k+r,k)
print("Timing identity, symmetric position pairing and conditional correction agree.")

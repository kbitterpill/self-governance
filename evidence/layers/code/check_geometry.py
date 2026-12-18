"""Reconstruct cycle coordinates, test determinant identities and verify projected walk estimates on small multigraphs."""
from fractions import Fraction as Q
from itertools import product, combinations, permutations
from math import prod
from random import Random
from functools import lru_cache

if not __debug__:
    raise SystemExit("Run with assertions enabled")
rng = Random(75391)


def det(A):
    A = [list(row) for row in A]
    sign=1
    last=1
    for i in range(len(A)-1):
        if not A[i][i]:
            k = next((k for k in range(i+1,len(A)) if A[k][i]),None)
            if k is None: return 0
            A[k],A[i]=A[i],A[k]
            sign=-sign
        for k in range(i+1,len(A)):
            for j in range(i+1,len(A)):
                num=A[i][i]*A[k][j]-A[k][i]*A[i][j]
                assert num%last==0
                A[k][j]=num//last
        last=A[i][i]
    return A[-1][-1]*sign


def graver_geometry(m):
    def column(a,b,c):
        return tuple((i==x)-(i==c) for x in [a,b] for i in range(m-1))
    lookup={}
    for a,b,c in product(range(m),repeat=3):
        if a==b==c: continue
        v=column(a,b,c)
        lookup[v]=(a,b,c)
        lookup[tuple(-x for x in v)]=(a,b,c)
    paths=set()
    for length in (2,3):
        for vs in permutations(range(3),length):
            for us in permutations(range(m),length):
                F=[[0,0,0] for _ in range(m)]
                for i in range(length):
                    F[us[i]][vs[i]] += 1
                    F[us[(i+1)%length]][vs[i]] -= 1
                paths.add(tuple(F[j][0] for j in range(m-1))+
                          tuple(-F[j][1] for j in range(m-1)))
    assert len(paths)==m*(m-1)*(2*m-1)
    assert paths==set(lookup)
    V=[v for v in sorted(paths) if next(x for x in v if x)>0]
    n=3*m-2
    samples=(combinations(V,2*m-2) if m<=3 else
             (tuple(rng.sample(V,2*m-2)) for _ in range(500)))
    nfull=0
    maxd=0
    for minor in samples:
        d=abs(det(minor))
        if not d: continue
        nfull+=1
        maxd=max(maxd,d)
        triples=[(i,i,i) for i in range(m)] + [lookup[v] for v in minor]
        rows=[[int(t[j]==i) for t in triples] for j in range(3) for i in range(m)]
        B0=[row for j,row in enumerate(rows) if j not in [m-1,2*m-1]]
        assert len(B0)==n and abs(det(B0))==d
        R=[row for j,row in enumerate(rows) if (j+1)%m]
        # Gram of retained rows after projection off constants, multiplied by n.
        H=[[n*sum(x*y for x,y in zip(r,s))-sum(r)*sum(s) for s in R] for r in R]
        assert det(H)==n**(3*m-4)*d*d
        subgrams = []
        for j in range(3):
            I=range(j*(m-1),(j+1)*(m-1))
            subgrams.append(det([[H[z][w] for w in I] for z in I]))
        assert Q(det(H),prod(subgrams))*prod(sum(r) for r in rows)==n*n*d*d
    print("m",m,"full minors examined",nfull,"largest tested determinant",maxd)


knots = [Q(0),Q(1,4),Q(1,2),Q(3,5),Q(3,4),Q(1),Q(9,8),Q(3,2),Q(3)]
v0 = [-1883,-1052,-596,-433,-283,-1,95,294,294]
u0 = [-1760,-1010,-626,-476,-251,-1,93,374,759]


def interp(f,x):
    assert 0<=x<=3
    j=next(j for j in range(1,len(knots)) if x<=knots[j])
    return Q(f[j-1],1000)+Q(f[j]-f[j-1],1000)*(x-knots[j-1])/(knots[j]-knots[j-1])


@lru_cache(None)
def degree_rhs(d):
    x=Q(3,d)
    y=(3-x)/2
    return (d*(1+2*interp(u0,x)),d*(29+92*interp(v0,x)+20*interp(v0,x*y)+4*interp(v0,x*y*y)))


def compose(n,k):
    for pivots in combinations(range(n+k-1),k-1):
        yield tuple(b-a-1 for a,b in zip((-1,)+pivots,pivots+(n+k-1,)))


def walk(m):
    # All m-by-m nonnegative matrices of total weight 3m-2 without empty row/column.
    # Return series from the rational Markov matrix, not from tree enumeration.
    n=3*m-2
    ns=0
    smallest2=smallest6=Q(1)
    for v in compose(n,m*m):
        B=[v[i*m:(i+1)*m] for i in range(m)]
        r=[sum(row) for row in B]
        c=[sum(col) for col in zip(*B)]
        if min(r+c)==0: continue
        ns+=1
        K=[[sum(Q(B[i][l]*B[j][l],r[i]*c[l]) for l in range(m)) for j in range(m)] for i in range(m)]
        assert all(sum(row)==1 for row in K)
        tr2=sum(K[i][i] for i in range(m))/m
        tr6=sum(K[i][j]*K[j][k]*K[k][i] for i,j,k in product(range(m),repeat=3))/m
        b2=sum(degree_rhs(d)[0] for d in r+c)/(18*m)
        b6=sum(degree_rhs(d)[1] for d in r+c)/(6*243*m)
        assert tr2>=b2 and tr6>=b6
        smallest2=min(smallest2,tr2-b2)
        smallest6=min(smallest6,tr6-b6)
    print("m",m,"multigraphs",ns,"minimum walk slacks",smallest2,smallest6)

if __name__ == '__main__':
    for m in (2,3,4,5): graver_geometry(m)
    for m in (2,3): walk(m)

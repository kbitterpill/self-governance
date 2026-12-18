"""Check both directions of the three-column contraction, including the large example."""
from itertools import combinations,product
from check_geometry import det
from check_block import eliminate
from pathlib import Path
from random import Random

if not __debug__:
    raise RuntimeError("Use Python without -O")

def expand(triples,m):
    # One row label per triple, including the root (0,0,0).
    t=[(i,i,i) for i in range(m)]+triples
    k=len(t)
    assert k==3*m-2
    eq=[]
    for c in range(3):
        for value in range(m):
            seq=[a for a in range(k) if t[a][c]==value]
            for i in seq[1:]:
                eq.append((c,i,seq[0]))
    assert len(eq)==2*(k-1)
    return eq,k

def four_matrix(eq,k):
    return [[int(c!=1)*((i==a)-(i==b)) for i in range(1,k)]+
            [int(c!=0)*((i==a)-(i==b)) for i in range(1,k)] for c,a,b in eq]

def contract(eq,k):
    colors=[]
    for c in range(3):
        col=list(range(k))
        for z,a,b in eq:
            if z!=c:continue
            x,y=col[a],col[b]
            assert x!=y
            col=[x if v==y else v for v in col]
        rem=sorted(set(col)-{col[0]})
        colors.append([([col[0]]+rem).index(i) for i in col])
    contracted=[[int(z[i]==u) for z in colors for u in range(1,max(z)+1)] for i in range(1,k)]
    assert len(contracted)==len(contracted[0])
    balanced=[(0,0,0)]
    off=[0]*3
    for _ in range(3):
        for i in range(1,k):
            balanced.append(tuple(c[i]+p if c[i] else 0 for c,p in zip(colors,off)))
        off=[p+max(z) for z,p in zip(colors,off)]
        colors=colors[1:]+colors[:1]
    assert off==[k-1]*3 and len(balanced)==3*k-2
    Y=[[int(t[c]==j) for c in range(3) for j in range(int(c<2),k)] for t in balanced]
    return contracted,Y

def cert(triples,m):
    eq,k=expand(triples,m)
    A=[[int(a==j)-int(c==j) for a in (x,y) for j in range(1,m)] for x,y,c in triples]
    d=abs(det(A))
    B=four_matrix(eq,k)
    e=abs(eliminate(B)) if d else abs(det(B))
    assert d==e
    C,Y=contract(eq,k)
    assert abs(det(C))==d
    assert (abs(eliminate(Y)) if d else abs(det(Y)))==d**3
    return d

if __name__=='__main__':
    rng=Random(91334)
    for m in range(2,7):
        choices=[z for z in product(range(m),repeat=3) if len(set(z))>1]
        vals=[cert(rng.sample(choices,2*m-2),m) for _ in range(20)]
        print("basis tests",m,"labels",len(vals),"cases")
    rows=[tuple(map(int,z.split())) for z in Path(__file__).with_name("block.txt").read_text().splitlines()]
    d=cert(rows,40)
    assert d==1016164413566042 and 1343**(3*39)<d*1000**(3*39)
    print("40-label trial",d,"118-label four-cycle determinant and its cube verified.")

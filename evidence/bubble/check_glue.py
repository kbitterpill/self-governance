"""Independent finite checks with holding steps and nonuniform weights."""
from fractions import Fraction as F
from itertools import product
from math import prod

def walk(w):
    p=[0]
    for x in w:
        p.append(p[-1]+x)
    return p

def weight(w,q):
    p=walk(w)
    n=sum(p.count(y)*(p.count(y)-1)//2 for y in set(p))
    return prod(3-abs(x) for x in w)*q**n

def paired_steps(q, alphabet):
    words=[(x,walk(x),weight(x,q)) for x in product(alphabet,repeat=3)]
    words=[t for t in words if t[2]>0]
    glued=set()
    hits=0
    for (a,x,w),(b,y,v) in product(words,repeat=2):
        j,i=max(((j,i) for j in range(4) for i in range(4) if y[j]==x[i]),
                 key=lambda t:(sum(t),t))
        u=tuple(-s for s in reversed(a[i:]))+b[j:]
        key=(a[:i],b[:j],u)
        assert key not in glued
        glued.add(key)
        assert weight(a[i:],q)*weight(b[j:],q)==weight(u,q)
        assert w*v <= weight(a[:i],q)*weight(b[:j],q)*weight(u,q)
        # With two offsets the same cut gives two valid concatenations.
        shift=next(s for s in alphabet if s>0)
        _,i,j=max((i+j,i,j) for i in range(4) for j in range(4)
                    if x[i]-y[j] in (0,shift))
        ell=shift-2*(x[i]-y[j])
        left=tuple(-s for s in reversed(a[i:]))
        right=b[j:]
        assert weight(left+right,q)==weight(left,q)*weight(right,q)
        assert weight(left+(ell,)+right,q)==weight(left,q)*weight(right,q)*(3-abs(ell))
        hits+=1
    print('q =',q,'injections and simultaneous joins',hits)

for q,alphabet in [(F(0),[-2,-1,1,2]),(F(1,3),[-2,-1,0,1,2]),(F(1),[-2,-1,0,1,2])]:
    paired_steps(q,alphabet)

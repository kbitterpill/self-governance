"""Check coverage in the permutation construction for closed Hamming balls.

Only binary and higher integer symbols are used. Large cases are restricted
to --full. This checks the explicit construction, not the extremal proof.
"""
from itertools import permutations, product
from math import factorial, prod
import sys


def signed_permutations(q):
    for p in permutations(range(q)):
        parity=sum(x>y for i,x in enumerate(p) for y in p[i+1:])%2
        yield p,parity


def verify(q,r,closed=True):
    n=q*r+int(closed)
    seen=[set(),set()]
    count=[0,0]
    step=[q**i for i in range(n)]
    for blocks in product(tuple(signed_permutations(q)),repeat=r):
        vals=sum((b[0] for b in blocks),())
        sign=sum(b[1] for b in blocks)%2
        for last in range(1+int(closed)):
            word=vals+((last,) if closed else ())
            code=sum(a*b for a,b in zip(word,step))
            c=sign^last
            count[c]+=1
            if closed:
                assert code not in seen[c]
                seen[c].add(code)
            for i,x in enumerate(word):
                for y in range(q):
                    if x!=y:
                        neighbor=code+(y-x)*step[i]
                        assert neighbor not in seen[c]
                        seen[c].add(neighbor)
    assert seen[0]==seen[1]
    per_side=factorial(q)**r//(1 if closed else 2)
    assert count==[per_side,per_side]
    assert len(seen[0])==per_side*(n*(q-1)+int(closed))
    lower=prod((j-int(closed)+r-1)//r for j in range(r+2,n+1))
    assert per_side==lower
    print(q,r,"closed" if closed else "open","words per side",per_side,"common centers",len(seen[0]))


if __name__=="__main__":
    for q,r in [(2,2),(3,1),(3,2),(4,2),(5,1)]+([(5,2),(6,1)] if "--full" in sys.argv else []):
        verify(q,r)
        if q>=3:
            verify(q,r,False)

"""Exact verification of the exposed Fibonacci construction in Section 9."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from math import gcd
if not __debug__:
    raise RuntimeError("Use Python without -O")


def check(n,h):
    rows = []
    costs = {}
    xs = [10*i + F((-1)**i, 2**i) for i in range(n+1)]
    ys = [F(10*i) for i in range(n+1)]
    ws = [x-y for x,y in zip(xs,ys)]
    def node(z,x,y):
        assert z not in costs
        costs[z] = (F(0),x,y)
    def R(d,i):return ("R",d,i)
    def A(i):return ("A",0,i)
    def B(i):return ("B",0,i)
    def D(i):return ("D",0,i)
    def E(i):return ("E",0,i)

    def switch(row,plus,minus):
        assert len(set(row)) == len(row)
        assert sorted(plus) == sorted(minus)
        assert all(a!=b for a,b in zip(plus,minus))
        def value(cols):return sum(costs[r][j] for r,j in zip(row,cols))
        v=value(plus)
        assert value(minus)==v
        assert all(value(pi)>v for pi in permutations(plus) if pi not in [plus,minus])
        form = {}
        for r,a,b in zip(row,plus,minus):
            form[r,a]=1
            form[r,b]=-1
        rows.append(form)
        return len(rows)-1

    def equal(a,b,c):
        i,j = dict(x=(1,0),y=(2,0),w=(1,2))[c]
        return switch((a,b),(i,j),(j,i))
    def three(a,b,c):
        return switch((a,b,c),(1,0,2),(0,2,1))
    def prev(i):
        return (i-2,i-1) if i%2==0 else (i-1,i-2)

    for i in range(2,n+1):
        j,k=prev(i)
        node(A(i),ys[i]+ws[k],ys[i]+1)
        node(B(i),xs[i]+1,xs[i]-ws[j])
    for d in range(h+1):
        for i in range(n+1):
            node(R(d,i),xs[i],ys[i])
        if d:
            equal(R(d,0),R(0,0),"w")
            if d==1:source=equal(R(d,1),R(0,1),"w")
            else:equal(R(d,1),E(d-1),"w")
        for i in range(2,n+1):
            j,k=prev(i)
            three(R(d,i),B(i),R(d,j))
            three(A(i),R(d,i),R(d,k))
        if d<h:
            node(D(d),ys[1]+ws[n],ys[1])
            node(E(d),ys[1]+ws[n],ys[1]+ws[n]-ws[1])
            equal(D(d),R(d,n),"w")
            equal(D(d),R(0,1),"y")
            equal(E(d),D(d),"x")
            if d:equal(E(d),E(0),"y")
            else:equal(E(d),R(0,1),"w")
    equal(R(h,n),R(0,n),"w")
    assert len(costs)==h*(n+3)+3*n-1

    # Eliminate the actual signed assignment forms, including all three columns.
    piv={}
    for j,f in enumerate(rows):
        v={a:F(c) for a,c in f.items()}
        tag={j:F(1)}
        while v:
            ix=max(v)
            p=v[ix]
            if ix not in piv:
                piv[ix]=({a:c/p for a,c in v.items()},{a:c/p for a,c in tag.items()})
                break
            for store,other in zip((v,tag),piv[ix]):
                for a,c in other.items():
                    new=store.get(a,0)-p*c
                    if new:store[a]=new
                    else:store.pop(a,None)
        assert bool(v)==(j+1<len(rows))
    assert tag[len(rows)-1]==1
    assert all(c.denominator==1 for c in tag.values())
    assert gcd(*(int(c) for c in tag.values()))==1
    a,b=0,1
    for _ in range(n):a,b=b,a+b
    assert abs(tag[source])==a**h
    col=Counter()
    for j,t in tag.items():
        for pos,val in rows[j].items():
            col[pos]+=t*val
    assert not any(col.values())
    print(f"n={n:2d}, h={h:2d}, rows={len(costs):4d}, source={a**h}, type={sum(map(abs,tag.values()))}, all layer optima and the unique primitive dependence verified.",flush=True)


if __name__=="__main__":
    for n,h in [(2,1),(3,2),(5,3),(7,5),(8,6),(12,8),(21,9)]:
        check(n,h)

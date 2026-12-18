"""A complete replacement, including the filler and the final support rank.
Only small integers are used. The raw array entries below are in units of 1/3.
"""
from collections import defaultdict
from itertools import product

if not __debug__: raise RuntimeError("Run with ordinary checks enabled")

def verify(table,n,d,total=3):
    assert table and all(min(p)>=0 and max(p)<n and len(p)==d for p in table)
    sums=defaultdict(int)
    for point,z in table.items():
        assert 0<z<=total
        for i in range(d):
            sums[(i,point[:i]+point[i+1:])]+=z
    assert len(sums)==d*n**(d-1)
    assert set(sums.values())=={total}

def rankmod(points,p=1009):
    """Column rank of the exact 0/1 line-sum matrix modulo a prime."""
    assert all(p%k!=0 for k in range(2,int(p**.5)+1))
    basis={}
    for point in points:
        row={(i,point[:i]+point[i+1:]):1 for i in range(len(point))}
        while row:
            pivot=min(row)
            if pivot not in basis:
                f=pow(row[pivot],-1,p)
                basis[pivot]={i:t*f%p for i,t in row.items()}
                break
            f=row[pivot]
            for i,t in basis[pivot].items():
                x=(row.get(i,0)-t*f)%p
                if x: row[i]=x
                elif i in row:del row[i]
    return len(basis)

def anchor(d):
    a=[
      "2100 0021 0210 1002".split(),
      "0120 2010 1002 0201".split(),
      "1011 0102 0120 2100".split(),
      "0102 1200 2001 0030".split()]
    table={}
    for point in product(range(4),repeat=d):
        i,j=point[:2]
        w=int(a[i][j][(sum(point[2:])+1)%4])
        if w:table[point]=w
    assert table[(0,)*d]==1
    verify(table,4,d)
    assert rankmod(table)==len(table)
    return table

def sample(d,s=8):
    assert s==8
    table={}
    def put(k,v):
        assert k not in table
        table[k]=v
    start=(0,)*d
    # Main block with weights 1/3 and 2/3 on two Latin arrays.
    for prev in product(range(s),repeat=d-1):
        for u in (0,1):
            put(prev+((u-sum(prev))%s,),1+u)
    verify(table,s,d)
    assert rankmod(table)==len(table)-1
    del table[start]
    assert rankmod(table)==len(table)
    T=(1,1)+(0,)*(d-2)
    z=anchor(d)
    def shift(g,x):
        return tuple(a*s+b for a,b in zip(g,x))
    for g in product(range(2),repeat=d):
        if not any(g):continue
        if sum(g)%2:
            put(shift(g,start),1)
            continue
        if g==T:
            for x,v in z.items():
                if x!=start:put(shift(g,x),v)
        else:
            put(shift(g,start),2)
        # A Latin filler on the complement of a subgroup cube of order 1 or 4.
        a=4 if g==T else 1
        for prev in product(range(s),repeat=d-1):
            v=0
            for u in prev:v^=u
            point=prev+(v,)
            if max(point)>=a: put(shift(g,point),3)
    verify(table,2*s,d)
    rank=rankmod(table)
    assert rank==len(table)
    print("Dimension",d,"order",2*s,"verified",d*(2*s)**(d-1),"lines, support and exact rank",rank)
    return table

if __name__=="__main__":
    for d in (3,4):sample(d)
